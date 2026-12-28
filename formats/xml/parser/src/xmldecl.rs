//! The XML declaration for the recognize stage (decision 0018, step 3c-4): [23] `XMLDecl` with
//! [24] `VersionInfo`, [80] `EncodingDecl` and [32] `SDDecl`, read from a position with the
//! one-end contract of `lex`. Each of the three is `kv` of the spec's layout lemmas: `S`, a
//! keyword, `Eq`, and a quoted value with no quote in it.

use crate::decl::{is_enc_name, is_version_num, is_yes_no};
#[cfg(verus_only)]
use crate::decls::{lemma_s_class, lemma_s_span, lemma_s_then, ws_to};
#[cfg(verus_only)]
use crate::elemdecl::lemma_sep_at;
#[cfg(verus_only)]
use crate::element::starts_outside;
#[cfg(verus_only)]
use crate::lex::{cost_ok, longest_run, one_end};
use crate::lex::{has_at, run_end};
#[cfg(verus_only)]
use crate::seq::*;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::encoding::{p_enc_name, p_enc_name_grammar, p_encoding_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::encoding::lemma_enc_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::prolog::lemma_version_num_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::prolog_layout::{
    is_quote, kv, lemma_quoted_value, plain_keyword, quoted,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::xml_decl::{
    lemma_encoding_decl_is_kv, lemma_sd_decl_is_kv, lemma_version_info_is_kv,
};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{
    p_eq, p_sd_decl, p_version_info, p_version_num, p_version_num_grammar, p_xml_decl, yes_no,
};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The value of each keyword: 0 `VersionNum`, 1 `EncName`, 2 `'yes' | 'no'`.
pub open spec fn val(which: u8) -> Lang {
    if which == 0 {
        p_version_num_grammar()
    } else if which == 1 {
        p_enc_name_grammar()
    } else {
        yes_no()
    }
}

/// No value has a quote in it.
pub proof fn lemma_val_no_quote(which: u8, w: Seq<u32>)
    requires
        val(which)(w),
    ensures
        forall|i: int| 0 <= i < w.len() ==> !is_quote(#[trigger] w[i]),
{
    lemma_version_num_grammar(w);
    lemma_enc_name_grammar(w);
    reveal_strlit("yes");
    reveal_strlit("no");
    assert(str("yes") =~= seq![0x79u32, 0x65, 0x73]);
    assert(str("no") =~= seq![0x6Eu32, 0x6F]);
    assert forall|i: int| 0 <= i < w.len() implies !is_quote(#[trigger] w[i]) by {
        if which == 0 {
            assert(p_version_num(w));
        } else if which == 1 {
            assert(p_enc_name(w));
        }
    }
}

/// The value check on `t[i..j]`.
fn check_val(t: &[u32], i: usize, j: usize, which: u8) -> (r: (bool, Ghost<nat>))
    requires
        i <= j <= t@.len(),
    ensures
        r.0 == val(which)(t@.subrange(i as int, j as int)),
        r.1@ <= 2 * (j - i) + 2,
{
    let s = slice_subrange(t, i, j);
    if which == 0 {
        let (b, Ghost(c)) = is_version_num(s);
        proof {
            lemma_version_num_grammar(s@);
        }
        (b, Ghost(c))
    } else if which == 1 {
        let (b, Ghost(c)) = is_enc_name(s);
        proof {
            lemma_enc_name_grammar(s@);
        }
        (b, Ghost(c))
    } else {
        (is_yes_no(s), Ghost(1))
    }
}

fn not_squote(x: u32) -> (r: bool)
    ensures
        r == (x != 0x27),
{
    x != 0x27
}

fn not_dquote(x: u32) -> (r: bool)
    ensures
        r == (x != 0x22),
{
    x != 0x22
}

/// A quoted value from `c`: the quote at `c`, the value, and the same quote at its first next
/// occurrence `d`.
#[verifier::spinoff_prover]
pub fn rec_quoted(t: &[u32], c: usize, which: u8) -> (r: (Option<usize>, Ghost<nat>))
    requires
        c <= t@.len(),
    ensures
        one_end(quoted(val(which)), t@, c as int, r.0),
        cost_ok(r.0, r.1@, t@, c as int, 4, 4),
{
    if !(c < t.len() && (t[c] == 0x27 || t[c] == 0x22)) {
        proof {
            assert forall|e: int| c <= e <= t@.len() implies !#[trigger] quoted(val(which))(t@.subrange(c as int, e)) by {
                lemma_quoted_value(val(which), t@.subrange(c as int, e));
            }
        }
        return (None, Ghost(1));
    }
    let q = t[c];
    let ghost nq = |x: u32| x != q;
    let (d, Ghost(c0)) = if q == 0x27 {
        run_end(t, c + 1, &not_squote, Ghost(|x: u32| x != 0x27u32))
    } else {
        run_end(t, c + 1, &not_dquote, Ghost(|x: u32| x != 0x22u32))
    };
    proof {
        assert(longest_run(nq, t@, c + 1, d as int));
    }
    let (ok, Ghost(c1)) = if d < t.len() {
        check_val(t, c + 1, d, which)
    } else {
        (false, Ghost(0nat))
    };
    proof {
        assert forall|e: int| c <= e <= t@.len() implies #[trigger] quoted(val(which))(t@.subrange(c as int, e)) == (ok && e
            == d + 1) by {
            let z = t@.subrange(c as int, e);
            lemma_quoted_value(val(which), z);
            if quoted(val(which))(z) {
                let w = z.subrange(1, z.len() - 1);
                lemma_val_no_quote(which, w);
                assert(z[z.len() - 1] == t@[e - 1]);
                assert(z[0] == t@[c as int]);
                if e - 1 > d {
                    assert(w[d - c - 1] == t@[d as int]);
                } else if e - 1 < d {
                    assert(nq(t@[e - 1]));
                }
                assert(w =~= t@.subrange(c + 1, d as int));
            }
            if ok && e == d + 1 {
                assert(z.subrange(1, z.len() - 1) =~= t@.subrange(c + 1, d as int));
                assert(z[0] == t@[c as int]);
                assert(z[z.len() - 1] == t@[d as int]);
            }
        }
    }
    if ok {
        (Some(d + 1), Ghost(c0 + c1 + 2))
    } else {
        (None, Ghost(c0 + c1 + 2))
    }
}

/// `kw` and `Eq` then the quote, from where the keyword starts.
proof fn lemma_kv_forms(kw: Seq<u32>, which: u8)
    ensures
        cat(p_eq(), quoted(val(which))) == cat(
            opt(p_s()),
            cat(lit(seq![0x3Du32]), cat(opt(p_s()), quoted(val(which)))),
        ),
        starts_outside(quoted(val(which)), space()),
{
    reveal_strlit("=");
    assert(str("=") =~= seq![0x3Du32]);
    lemma_assoc(opt(p_s()), cat(lit(seq![0x3Du32]), opt(p_s())), quoted(val(which)));
    lemma_assoc(lit(seq![0x3Du32]), opt(p_s()), quoted(val(which)));
    assert forall|w: Seq<u32>| #[trigger] quoted(val(which))(w) implies w.len() >= 1 && !space()(w[0]) by {
        lemma_quoted_value(val(which), w);
    }
}

/// `S kw Eq quoted(value)` from `p`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn rec_kv(t: &[u32], p: usize, kw: &[u32], which: u8) -> (r: (Option<usize>, Ghost<nat>))
    requires
        p <= t@.len(),
        plain_keyword(kw@),
        kw@.len() <= 10,
    ensures
        one_end(kv(kw@, val(which)), t@, p as int, r.0),
        cost_ok(r.0, r.1@, t@, p as int, 6, 20),
{
    let ghost q = quoted(val(which));
    let ghost rest = cat(lit(kw@), cat(p_eq(), q));
    proof {
        lemma_kv_forms(kw@, which);
        lemma_lit_starts(kw@, cat(p_eq(), q), space());
        lemma_s_class();
    }
    let (a, Ghost(c0)) = run_end(t, p, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| p <= e <= t@.len() implies #[trigger] kv(kw@, val(which))(t@.subrange(p as int, e)) == (a
            > p && a <= e && rest(t@.subrange(a as int, e))) by {
            lemma_s_then(rest, t@, p as int, a as int, e);
        }
    }
    let (h, Ghost(c1)) = has_at(t, a, kw);
    if a == p || !h {
        proof {
            assert forall|e: int| p <= e <= t@.len() implies !#[trigger] kv(kw@, val(which))(t@.subrange(p as int, e)) by {
                if a <= e {
                    lemma_cat_lit(kw@, cat(p_eq(), q), t@, a as int, e);
                }
            }
        }
        return (None, Ghost(c0 + c1 + 1));
    }
    let _n = t.len();
    proof {
        assert(a + kw@.len() <= _n);
    }
    let b0 = a + kw.len();
    let (b, Ghost(c2)) = run_end(t, b0, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| p <= e <= t@.len() implies #[trigger] kv(kw@, val(which))(t@.subrange(p as int, e)) == (b
            < e && t@[b as int] == 0x3D && cat(opt(p_s()), q)(t@.subrange(b + 1, e))) by {
            if a <= e {
                lemma_cat_lit(kw@, cat(p_eq(), q), t@, a as int, e);
                if b0 <= e {
                    lemma_sep_at(seq![0x3Du32], cat(opt(p_s()), q), t@, b0 as int, b as int, e);
                }
            }
        }
    }
    if !(b < t.len() && t[b] == 0x3D) {
        return (None, Ghost(c0 + c1 + c2 + 1));
    }
    let (c, Ghost(c3)) = run_end(t, b + 1, &is_space, Ghost(space()));
    let (rq, Ghost(c4)) = rec_quoted(t, c, which);
    proof {
        assert forall|e: int| p <= e <= t@.len() implies #[trigger] kv(kw@, val(which))(t@.subrange(p as int, e)) == (c
            <= e && q(t@.subrange(c as int, e))) by {
            if b + 1 <= e {
                lemma_cat_run(opt(p_s()), q, space(), t@, b + 1, c as int, e);
                lemma_s_span(t@, b + 1, c as int);
            }
        }
        lemma_one_end_from(kv(kw@, val(which)), q, t@, p as int, c as int, rq);
    }
    (rq, Ghost(c0 + c1 + c2 + c3 + c4 + 1))
}

// --- XMLDecl ([23]) -------------------------------------------------------------------------------

/// `S? '?>'`.
pub open spec fn close_q() -> Lang {
    cat(opt(p_s()), lit(seq![0x3Fu32, 0x3E]))
}

/// `SDDecl? S? '?>'`.
pub open spec fn sd_close() -> Lang {
    cat(opt(p_sd_decl()), close_q())
}

/// `EncodingDecl? SDDecl? S? '?>'`.
pub open spec fn ed_rest() -> Lang {
    cat(opt(p_encoding_decl()), sd_close())
}

/// The keywords, as sequences.
pub proof fn lemma_xml_words()
    ensures
        str("version") == seq![0x76u32, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E],
        str("encoding") == seq![0x65u32, 0x6E, 0x63, 0x6F, 0x64, 0x69, 0x6E, 0x67],
        str("standalone") == seq![0x73u32, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65],
        str("<?xml") == seq![0x3Cu32, 0x3F, 0x78, 0x6D, 0x6C],
        str("?>") == seq![0x3Fu32, 0x3E],
        plain_keyword(str("version")),
        plain_keyword(str("encoding")),
        plain_keyword(str("standalone")),
        p_version_info() == kv(str("version"), val(0)),
        p_encoding_decl() == kv(str("encoding"), val(1)),
        p_sd_decl() == kv(str("standalone"), val(2)),
        p_xml_decl() == cat(lit(str("<?xml")), cat(p_version_info(), ed_rest())),
{
    reveal_strlit("version");
    reveal_strlit("encoding");
    reveal_strlit("standalone");
    reveal_strlit("<?xml");
    reveal_strlit("?>");
    assert(str("version") =~= seq![0x76u32, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]);
    assert(str("encoding") =~= seq![0x65u32, 0x6E, 0x63, 0x6F, 0x64, 0x69, 0x6E, 0x67]);
    assert(str("standalone") =~= seq![0x73u32, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65]);
    assert(str("<?xml") =~= seq![0x3Cu32, 0x3F, 0x78, 0x6D, 0x6C]);
    assert(str("?>") =~= seq![0x3Fu32, 0x3E]);
    lemma_version_info_is_kv();
    lemma_encoding_decl_is_kv();
    lemma_sd_decl_is_kv();
}

/// A `kv` from `x`, with the white space ending at `a`, has its keyword at `a`.
pub proof fn lemma_kv_head(kw: Seq<u32>, which: u8, t: Seq<u32>, x: int, a: int, e: int)
    requires
        plain_keyword(kw),
        ws_to(t, x, a),
        x <= e <= t.len(),
        kv(kw, val(which))(t.subrange(x, e)),
    ensures
        a > x,
        a < e,
        a < t.len(),
        t[a] == kw[0],
{
    let rest = cat(lit(kw), cat(p_eq(), quoted(val(which))));
    lemma_lit_starts(kw, cat(p_eq(), quoted(val(which))), space());
    lemma_s_then(rest, t, x, a, e);
    lemma_lit_char(kw, cat(p_eq(), quoted(val(which))), t, a, e, 0);
}

/// `S? '?>'` from `x`, with the white space ending at `a`.
pub proof fn lemma_close_q_at(t: Seq<u32>, x: int, a: int, e: int)
    requires
        ws_to(t, x, a),
        x <= e <= t.len(),
    ensures
        close_q()(t.subrange(x, e)) == (a + 2 <= t.len() && t[a] == 0x3F && t[a + 1] == 0x3E && e == a + 2),
{
    lemma_close_lit_at(seq![0x3Fu32, 0x3E], t, x, a, e);
    if e == a + 2 && a + 2 <= t.len() {
        assert(t.subrange(a, e)[0] == t[a]);
        assert(t.subrange(a, e)[1] == t[a + 1]);
        if t[a] == 0x3F && t[a + 1] == 0x3E {
            assert(t.subrange(a, e) =~= seq![0x3Fu32, 0x3E]);
        }
    }
}

/// `S? '?>'` from `x`.
pub fn rec_close_q(t: &[u32], x: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        x <= t@.len(),
    ensures
        one_end(close_q(), t@, x as int, r.0),
        cost_ok(r.0, r.1@, t@, x as int, 2, 2),
{
    let (a, Ghost(c)) = run_end(t, x, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| x <= e <= t@.len() implies #[trigger] close_q()(t@.subrange(x as int, e)) == (a + 2
            <= t@.len() && t@[a as int] == 0x3F && t@[a + 1] == 0x3E && e == a + 2) by {
            lemma_close_q_at(t@, x as int, a as int, e);
        }
    }
    if a < t.len() && t.len() - a >= 2 && t[a] == 0x3F && t[a + 1] == 0x3E {
        (Some(a + 2), Ghost(c + 1))
    } else {
        (None, Ghost(c + 1))
    }
}

/// `SDDecl? S? '?>'` from `x`: after the white space, `s` starts the `SDDecl`.
#[verifier::spinoff_prover]
pub fn rec_sd_close(t: &[u32], x: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        x <= t@.len(),
    ensures
        one_end(sd_close(), t@, x as int, r.0),
        cost_ok(r.0, r.1@, t@, x as int, 8, 24),
{
    let sa: [u32; 10] = [0x73, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65];
    proof {
        lemma_xml_words();
        assert(sa@ =~= str("standalone"));
        lemma_cat_opt_eq(p_sd_decl(), close_q());
    }
    let (a, Ghost(c0)) = run_end(t, x, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| x <= e <= t@.len() implies #[trigger] close_q()(t@.subrange(x as int, e)) == (a + 2
            <= t@.len() && t@[a as int] == 0x3F && t@[a + 1] == 0x3E && e == a + 2) by {
            lemma_close_q_at(t@, x as int, a as int, e);
        }
        assert forall|e: int| x <= e <= t@.len() && #[trigger] p_sd_decl()(t@.subrange(x as int, e)) implies a > x && a
            < t@.len() && t@[a as int] == 0x73 by {
            lemma_kv_head(str("standalone"), 2, t@, x as int, a as int, e);
        }
    }
    if a > x && a < t.len() && t[a] == 0x73 {
        let (rs, Ghost(c1)) = rec_kv(t, x, sa.as_slice(), 2);
        let (rc, Ghost(c2)) = match rs {
            Some(j) => rec_close_q(t, j),
            None => (None, Ghost(0nat)),
        };
        proof {
            if let Some(j) = rs {
                lemma_kv_head(str("standalone"), 2, t@, x as int, a as int, j as int);
            }
            lemma_cat_ends(p_sd_decl(), close_q(), t@, x as int, rs, rc);
            lemma_alt_ends(close_q(), cat(p_sd_decl(), close_q()), t@, x as int, None, rc);
        }
        return (rc, Ghost(c0 + c1 + c2 + 1));
    }
    let (rc, Ghost(c1)) = rec_close_q(t, x);
    proof {
        assert forall|e: int| x <= e <= t@.len() implies !#[trigger] cat(p_sd_decl(), close_q())(t@.subrange(x as int, e)) by {
            if cat(p_sd_decl(), close_q())(t@.subrange(x as int, e)) {
                let q = lemma_mid(p_sd_decl(), close_q(), t@, x as int, e);
            }
        }
        lemma_alt_ends(close_q(), cat(p_sd_decl(), close_q()), t@, x as int, rc, None);
        if let Some(f) = rc {
            lemma_close_q_at(t@, x as int, a as int, f as int);
        }
    }
    (rc, Ghost(c0 + c1 + 1))
}

/// `SDDecl? S? '?>'` from `x`, with the white space ending at `a`: `s` or `?` is at `a`, before
/// the end.
pub proof fn lemma_sd_close_head(t: Seq<u32>, x: int, a: int, e: int)
    requires
        ws_to(t, x, a),
        x <= e <= t.len(),
        sd_close()(t.subrange(x, e)),
    ensures
        a < e,
        a < t.len(),
        t[a] == 0x73 || t[a] == 0x3F,
{
    lemma_xml_words();
    lemma_cat_opt_eq(p_sd_decl(), close_q());
    if close_q()(t.subrange(x, e)) {
        lemma_close_q_at(t, x, a, e);
    } else {
        let q = lemma_mid(p_sd_decl(), close_q(), t, x, e);
        lemma_kv_head(str("standalone"), 2, t, x, a, q);
    }
}

/// `EncodingDecl? SDDecl? S? '?>'` from `x`: after the white space, `e` starts the
/// `EncodingDecl`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn rec_ed_rest(t: &[u32], x: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        x <= t@.len(),
    ensures
        one_end(ed_rest(), t@, x as int, r.0),
        cost_ok(r.0, r.1@, t@, x as int, 10, 50),
{
    let en: [u32; 8] = [0x65, 0x6E, 0x63, 0x6F, 0x64, 0x69, 0x6E, 0x67];
    proof {
        lemma_xml_words();
        assert(en@ =~= str("encoding"));
        lemma_cat_opt_eq(p_encoding_decl(), sd_close());
        lemma_cat_opt_eq(p_sd_decl(), close_q());
    }
    let (a, Ghost(c0)) = run_end(t, x, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| x <= e <= t@.len() && #[trigger] p_encoding_decl()(t@.subrange(x as int, e)) implies a > x
            && a < t@.len() && t@[a as int] == 0x65 by {
            lemma_kv_head(str("encoding"), 1, t@, x as int, a as int, e);
        }
    }
    if a > x && a < t.len() && t[a] == 0x65 {
        let (re, Ghost(c1)) = rec_kv(t, x, en.as_slice(), 1);
        let (rc, Ghost(c2)) = match re {
            Some(j) => rec_sd_close(t, j),
            None => (None, Ghost(0nat)),
        };
        proof {
            lemma_cat_ends(p_encoding_decl(), sd_close(), t@, x as int, re, rc);
            // Without it, the rest would need `s` or `?` at `a`.
            assert forall|e: int| x <= e <= t@.len() implies !#[trigger] sd_close()(t@.subrange(x as int, e)) by {
                if sd_close()(t@.subrange(x as int, e)) {
                    lemma_sd_close_head(t@, x as int, a as int, e);
                }
            }
            if let Some(j) = re {
                lemma_kv_head(str("encoding"), 1, t@, x as int, a as int, j as int);
            }
            lemma_alt_ends(sd_close(), cat(p_encoding_decl(), sd_close()), t@, x as int, None, rc);
        }
        return (rc, Ghost(c0 + c1 + c2 + 1));
    }
    let (rc, Ghost(c1)) = rec_sd_close(t, x);
    proof {
        assert forall|e: int| x <= e <= t@.len() implies !#[trigger] cat(p_encoding_decl(), sd_close())(
            t@.subrange(x as int, e),
        ) by {
            if cat(p_encoding_decl(), sd_close())(t@.subrange(x as int, e)) {
                let q = lemma_mid(p_encoding_decl(), sd_close(), t@, x as int, e);
            }
        }
        lemma_alt_ends(sd_close(), cat(p_encoding_decl(), sd_close()), t@, x as int, rc, None);
        if let Some(f) = rc {
            lemma_sd_close_head(t@, x as int, a as int, f as int);
        }
    }
    (rc, Ghost(c0 + c1 + 1))
}

/// Production [23] `XMLDecl` from `i`: `'<?xml' VersionInfo EncodingDecl? SDDecl? S? '?>'`.
#[verifier::spinoff_prover]
pub fn rec_xml_decl(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_xml_decl(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 10, 80),
{
    let open: [u32; 5] = [0x3C, 0x3F, 0x78, 0x6D, 0x6C];
    let ver: [u32; 7] = [0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E];
    proof {
        lemma_xml_words();
        assert(open@ =~= str("<?xml"));
        assert(ver@ =~= str("version"));
    }
    let (h, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !h {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_xml_decl()(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("<?xml"), cat(p_version_info(), ed_rest()), t@, i as int, e);
            }
        }
        return (None, Ghost(c0));
    }
    let _n = t.len();
    proof {
        assert(i + 5 <= _n);
    }
    let k = i + 5;
    let (rv, Ghost(c1)) = rec_kv(t, k, ver.as_slice(), 0);
    let (r, Ghost(c2)) = match rv {
        Some(j) => rec_ed_rest(t, j),
        None => (None, Ghost(0nat)),
    };
    proof {
        lemma_cat_ends(p_version_info(), ed_rest(), t@, k as int, rv, r);
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_xml_decl()(t@.subrange(i as int, e)) == (k <= e
            && cat(p_version_info(), ed_rest())(t@.subrange(k as int, e))) by {
            lemma_cat_lit(str("<?xml"), cat(p_version_info(), ed_rest()), t@, i as int, e);
        }
        lemma_one_end_from(p_xml_decl(), cat(p_version_info(), ed_rest()), t@, i as int, k as int, r);
    }
    (r, Ghost(c0 + c1 + c2 + 1))
}

} // verus!
