//! The items of a replacement text (decision 0018, step 5, for Bind): whether a text is
//! `dtd::wfc_pes_in_internal_subset` ([28b] `intSubset` with no parameter-entity reference inside a
//! declaration, WFC PEs in Internal Subset, §2.8), and its pieces when it is. The internal subset's
//! recognizer `doctype::rec_subset_close` reads the text followed by `]>`.

#[cfg(verus_only)]
use crate::decls::close_gt_l;
use crate::doctype::rec_subset_close;
#[cfg(verus_only)]
use crate::doctype::{piece, sub_close, subset_close, subset_closed};
#[cfg(verus_only)]
use crate::lex::one_end;
#[cfg(verus_only)]
use crate::seq::{lemma_cat_at, lemma_star_sub, star_then, sub_lang};
use crate::skeleton::Item;
#[cfg(verus_only)]
use crate::skeleton::{item_ok, items_tile, subset_kind};
#[cfg(verus_only)]
use pruvo_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_spec::dtd::*;
#[cfg(verus_only)]
use pruvo_spec::expansion::int_subset_legal_chars;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::fuel::lemma_markupdecl_without_pe;
#[cfg(verus_only)]
use pruvo_spec::interp::grammar::lemma_plus_class;
use vstd::prelude::*;

verus! {

/// Items that tile `[0, n)` of `t` tile it in any text that agrees with `t` before `n`.
proof fn lemma_items_prefix(t: Seq<u32>, r: Seq<u32>, v: Seq<Item>, n: int)
    requires
        items_tile(t, v, 0, n, subset_kind()),
        0 <= n <= t.len(),
        r == t.subrange(0, n),
    ensures
        items_tile(r, v, 0, n, subset_kind()),
{
    assert forall|q: int| 0 <= q < v.len() implies v[q].end <= n by {
        lemma_item_end(t, v, n, q);
    }
    assert forall|q: int| 0 <= q < v.len() implies item_ok(r, #[trigger] v[q]) && subset_kind()(v[q].kind) by {
        assert(item_ok(t, v[q]));
        assert(r.subrange(v[q].start as int, v[q].end as int) =~= t.subrange(v[q].start as int, v[q].end as int));
    }
}

/// Every item of a tiling of `[0, n)` ends by `n`.
proof fn lemma_item_end(t: Seq<u32>, v: Seq<Item>, n: int, q: int)
    requires
        items_tile(t, v, 0, n, subset_kind()),
        0 <= q < v.len(),
    ensures
        v[q].end <= n,
    decreases v.len() - q,
{
    assert(item_ok(t, v[q]));
    if q + 1 < v.len() {
        lemma_item_end(t, v, n, q + 1);
        assert(item_ok(t, v[q + 1]));
        assert(v[q].end == v[q + 1].start);
    }
}

/// `S? '>'` holds only of white space and then `>`.
proof fn lemma_close_spaces(w: Seq<u32>, q: int)
    requires
        close_gt_l()(w),
        0 <= q < w.len() - 1,
    ensures
        space()(w[q]),
{
    reveal_strlit(">");
    assert(str(">") =~= seq![0x3Eu32]);
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let m = lemma_mid(opt(p_s()), lit(str(">")), w, 0, n);
    assert(w.subrange(m, n) =~= seq![0x3Eu32]);
    if m > 0 {
        lemma_plus_class(space(), w.subrange(0, m));
        assert(w.subrange(0, m)[q] == w[q]);
    }
}

/// Whether `r` is `wfc_pes_in_internal_subset` (`res.0`), and then its pieces (`res.1`). At most
/// `410 * r.len() + 900` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn text_items(r: &[u32]) -> (res: (bool, Vec<Item>, Ghost<nat>))
    requires
        r@.len() + 2 <= usize::MAX,
    ensures
        res.0 == wfc_pes_in_internal_subset()(r@),
        res.0 ==> items_tile(r@, res.1@, 0, r@.len() as int, subset_kind()),
        res.2@ <= 410 * r@.len() + 900,
{
    let n = r.len();
    let mut t: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == r@.len(),
            t@ == r@.subrange(0, i as int),
        decreases n - i,
    {
        t.push(r[i]);
        i += 1;
        proof {
            assert(t@ =~= r@.subrange(0, i as int));
        }
    }
    t.push(0x5D);
    t.push(0x3E);
    let ghost tt = t@;
    proof {
        assert(tt.subrange(0, n as int) =~= r@);
        assert(tt[n as int] == 0x5D && tt[n + 1] == 0x3E);
    }
    let (f, s, _sl, Ghost(c)) = rec_subset_close(&t, 0, false);
    let ok = match f {
        Some(_) => s.end == n && s.pes_ok,
        None => false,
    };
    proof {
        if wfc_pes_in_internal_subset()(r@) {
            // `r ]>` is `intSubset ']' S? '>'`, so the recognizer finds it, and its `]` is at `n`.
            lemma_markupdecl_without_pe_sub();
            lemma_star_sub(alt(markupdecl_without_pe(), p_decl_sep()), piece(), r@);
            reveal_strlit("]");
            reveal_strlit(">");
            assert(str("]") =~= seq![0x5Du32]);
            assert(str(">") =~= seq![0x3Eu32]);
            assert(tt.subrange(n as int, n + 1) =~= seq![0x5Du32]);
            assert(tt.subrange(n + 1, n + 2) =~= seq![0x3Eu32]);
            assert(tt.subrange(n + 1, n + 1).len() == 0);
            assert(opt(p_s())(tt.subrange(n + 1, n + 1)));
            lemma_cat_at(opt(p_s()), lit(str(">")), tt, n + 1, n + 1, n + 2);
            lemma_cat_at(lit(str("]")), close_gt_l(), tt, n as int, n + 1, n + 2);
            lemma_cat_at(star(piece()), sub_close(), tt, 0, n as int, n + 2);
            assert(tt.subrange(0, n + 2) =~= tt);
            assert(subset_close()(tt.subrange(0, n + 2)));
            let e = s.end as int;
            assert(f == Some((n + 2) as usize));
            if e < n {
                lemma_close_spaces(tt.subrange(e + 1, n + 2), n - e - 1);
                assert(tt.subrange(e + 1, n + 2)[n - e - 1] == tt[n as int]);
            }
            if e == n + 1 {
                assert(tt[e] == 0x3E);
            }
            assert(e == n);
            assert(tt.subrange(0, e) =~= r@);
        }
        if ok {
            assert(tt.subrange(0, n as int) =~= r@);
            lemma_items_prefix(tt, r@, s.items@, n as int);
        }
    }
    (ok, s.items, Ghost((4 * n + 24 + c) as nat))
}

/// Whether `t[..n]` is `int_subset_legal_chars` (§4.1, WFC: Legal Character on its entity values
/// and default values), where `t` is `t[..n]` followed by `]>`: read as an internal subset and its
/// close, with the legal flag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn closed_legal(t: &[u32], n: usize) -> (res: (bool, Ghost<nat>))
    requires
        t@.len() == n + 2,
        t@[n as int] == 0x5D,
        t@[n + 1] == 0x3E,
    ensures
        res.0 == int_subset_legal_chars()(t@.subrange(0, n as int)),
        res.1@ <= 414 * n + 877,
{
    let ghost tt = t@;
    let ghost r = t@.subrange(0, n as int);
    let (f, s, sl, Ghost(c)) = rec_subset_close(t, 0, true);
    let ok = match f {
        Some(_) => s.end == n && sl,
        None => false,
    };
    proof {
        crate::doctype::lemma_pl_sub();
        if int_subset_legal_chars()(r) {
            // `r ]>` is `intSubset ']' S? '>'`, so the recognizer finds it, and its `]` is at `n`.
            lemma_star_sub(crate::doctype::pl(), piece(), r);
            reveal_strlit("]");
            reveal_strlit(">");
            assert(str("]") =~= seq![0x5Du32]);
            assert(str(">") =~= seq![0x3Eu32]);
            assert(tt.subrange(n as int, n + 1) =~= seq![0x5Du32]);
            assert(tt.subrange(n + 1, n + 2) =~= seq![0x3Eu32]);
            assert(tt.subrange(n + 1, n + 1).len() == 0);
            assert(opt(p_s())(tt.subrange(n + 1, n + 1)));
            lemma_cat_at(opt(p_s()), lit(str(">")), tt, n + 1, n + 1, n + 2);
            lemma_cat_at(lit(str("]")), close_gt_l(), tt, n as int, n + 1, n + 2);
            lemma_cat_at(star(piece()), sub_close(), tt, 0, n as int, n + 2);
            assert(tt.subrange(0, n + 2) =~= tt);
            assert(subset_close()(tt.subrange(0, n + 2)));
            let e = s.end as int;
            assert(f == Some((n + 2) as usize));
            if e < n {
                lemma_close_spaces(tt.subrange(e + 1, n + 2), n - e - 1);
                assert(tt.subrange(e + 1, n + 2)[n - e - 1] == tt[n as int]);
            }
            if e == n + 1 {
                assert(tt[e] == 0x3E);
            }
            assert(e == n);
        }
    }
    (ok, Ghost(c))
}

/// Whether `r` is `int_subset_legal_chars` (§4.1, WFC: Legal Character on its entity values and
/// default values): a copy of `r` followed by `]>`, read by `closed_legal`. At most
/// `418 * r.len() + 901` steps.
#[verifier::spinoff_prover]
pub fn text_legal(r: &[u32]) -> (res: (bool, Ghost<nat>))
    requires
        r@.len() + 2 <= usize::MAX,
    ensures
        res.0 == int_subset_legal_chars()(r@),
        res.1@ <= 418 * r@.len() + 901,
{
    let n = r.len();
    let mut t: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == r@.len(),
            t@ == r@.subrange(0, i as int),
        decreases n - i,
    {
        t.push(r[i]);
        i += 1;
        proof {
            assert(t@ =~= r@.subrange(0, i as int));
        }
    }
    t.push(0x5D);
    t.push(0x3E);
    proof {
        assert(t@.subrange(0, n as int) =~= r@);
    }
    let (ok, Ghost(c)) = closed_legal(t.as_slice(), n);
    (ok, Ghost((4 * n + 24 + c) as nat))
}

/// Whether the text `o` holds is `int_subset_legal_chars`, read in place: `]>` pushed after it for
/// `closed_legal`, then taken off again, so `o` ends as it began. No copy, and no bound on `o`'s
/// length beyond what a vector can hold. At most `414 * o.len() + 882` steps.
#[verifier::spinoff_prover]
pub fn text_legal_vec(o: &mut Vec<u32>) -> (res: (bool, Ghost<nat>))
    ensures
        final(o)@ == old(o)@,
        res.0 == int_subset_legal_chars()(old(o)@),
        res.1@ <= 414 * old(o)@.len() + 882,
{
    let ghost o0 = o@;
    let n = o.len();
    o.push(0x5D);
    o.push(0x3E);
    // The vector's length is a `usize`, so `n + 2` fits.
    let _m = o.len();
    proof {
        assert(_m == n + 2);
        assert(o@.subrange(0, n as int) =~= o0);
    }
    let (ok, Ghost(c)) = closed_legal(o.as_slice(), n);
    let _ = o.pop();
    let _ = o.pop();
    proof {
        assert(o@ =~= o0);
    }
    (ok, Ghost(c + 5))
}

/// A declaration without parameter-entity references, or a `DeclSep`, is a piece.
proof fn lemma_markupdecl_without_pe_sub()
    ensures
        sub_lang(alt(markupdecl_without_pe(), p_decl_sep()), piece()),
{
    assert forall|w: Seq<u32>| #[trigger] alt(markupdecl_without_pe(), p_decl_sep())(w) implies piece()(w) by {
        if markupdecl_without_pe()(w) {
            lemma_markupdecl_without_pe(w);
        }
    }
}

} // verus!
