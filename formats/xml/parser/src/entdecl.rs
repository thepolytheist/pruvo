//! WFC Entity Declared over the skeleton (decision 0018, step 5): the names the internal subset
//! declares, sorted once, and a walk over the document element's events that looks up the name
//! of every entity reference, in content and in attribute values.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{
    att_name, att_ok, atts_tile, bd, lemma_att_at, lemma_attribute_head, lemma_bd_mono,
    lemma_piece_one, lemma_tag_with, tag_with,
};
#[cfg(verus_only)]
use crate::seq::{lemma_cat_at, lemma_cat_sub, lemma_star_sub, sub_lang};
use crate::sortnames::cmp2;
#[cfg(verus_only)]
use crate::sortnames::{
    clog, lemma_clog_mono, lemma_lex_antisym, lemma_lex_refl, lemma_lex_total, lemma_lex_trans,
    lex_le, nm, sorted_perm, spans_ok,
};
#[cfg(verus_only)]
use crate::tags::{close_of, closer, tag_parts};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{
    att_value_char_dquote, att_value_char_squote, p_att_value, p_s, space,
};
#[cfg(verus_only)]
use pruvo_xml_spec::element::{attributes, p_attribute};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{att_value_in, attribute_in, empty_elem_tag_in, stag_in};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{entity_ref_in, predefined_entity, reference_in};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::common::value_char;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::s_attr;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::{lemma_cat_lit_left, lemma_delimited};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::references::{lemma_reference_shape, ref_shape};
#[cfg(verus_only)]
use pruvo_xml_spec::names::name_char;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::p_eq;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, p_entity_ref, p_reference};
use vstd::prelude::*;

verus! {

// --- Looking a name up among sorted ones ------------------------------------------------------------

/// Some span of `v` has the name `n`.
pub open spec fn in_list(t: Seq<u32>, v: Seq<Att>, n: Seq<u32>) -> bool {
    exists|x: int| 0 <= x < v.len() && #[trigger] att_name(t, v[x]) == n
}

/// One halving of the search's range: its size is at most half of what it was.
proof fn lemma_halve(m: nat, sz: nat, sz2: nat, it: nat)
    requires
        sz > 0,
        it + clog(sz) <= clog(m),
        sz2 <= sz / 2,
    ensures
        sz2 > 0 ==> it + 1 + clog(sz2) <= clog(m),
        it + 1 <= clog(m) + 1,
{
    if sz2 > 0 {
        assert(sz > 1);
        lemma_clog_mono(sz2, ((sz + 1) / 2) as nat);
    }
}

/// Which span of `v`, in the text `u`, has the name `t[a0..a1]`, if any, with `s` the spans in order
/// of their names: a binary search, at most `clog(|v|) + 1` comparisons.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn find_pos(u: &[u32], v: &[Att], s: &[usize], t: &[u32], a0: usize, a1: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        sorted_perm(u@, v@, s@, 0, v@.len() as int),
        spans_ok(u@, v@, 0, v@.len() as int),
        a0 <= a1 <= t@.len(),
    ensures
        match r.0 {
            Some(x) => x < v@.len() && att_name(u@, v@[x as int]) == t@.subrange(a0 as int, a1 as int),
            None => !in_list(u@, v@, t@.subrange(a0 as int, a1 as int)),
        },
        r.1@ <= (clog(v@.len() as nat) + 1) * (a1 - a0 + 4) + 1,
{
    let ghost n = t@.subrange(a0 as int, a1 as int);
    let ghost m = v@.len() as nat;
    let mut lo: usize = 0;
    let mut hi: usize = s.len();
    let ghost mut it: nat = 0;
    let ghost mut cost: nat = 1;
    while lo < hi
        invariant
            sorted_perm(u@, v@, s@, 0, v@.len() as int),
            spans_ok(u@, v@, 0, v@.len() as int),
            n == t@.subrange(a0 as int, a1 as int),
            m == v@.len(),
            s@.len() == m,
            a0 <= a1 <= t@.len(),
            lo <= hi <= s@.len(),
            forall|p: int| 0 <= p < lo ==> lex_le(nm(u@, v@, #[trigger] s@[p] as int), n) && nm(u@, v@, s@[p] as int) != n,
            forall|p: int| hi <= p < s@.len() ==> lex_le(n, nm(u@, v@, #[trigger] s@[p] as int)) && nm(u@, v@, s@[p] as int) != n,
            hi - lo > 0 ==> it + clog((hi - lo) as nat) <= clog(m),
            hi - lo == 0 ==> it <= clog(m) + 1,
            cost <= it * (a1 - a0 + 4) + 1,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let x = s[mid];
        let (le, same, Ghost(c1)) = cmp2(u, v[x].start, v[x].name_end, t, a0, a1);
        let ghost l = (a1 - a0 + 4) as nat;
        proof {
            assert(0 <= x < m);
            assert(c1 <= a1 - a0 + 2);
            assert(cost + c1 + 2 <= (it + 1) * l + 1) by (nonlinear_arith)
                requires
                    cost <= it * l + 1,
                    c1 + 2 <= l,
            ;
            cost = cost + c1 + 2;
        }
        if same {
            proof {
                assert(att_name(u@, v@[x as int]) == n);
                assert(it <= clog(m));
                assert((it + 1) * l + 1 <= (clog(m) + 1) * l + 1) by (nonlinear_arith)
                    requires
                        it <= clog(m),
                ;
            }
            return (Some(x), Ghost(cost));
        }
        let ghost sz = (hi - lo) as nat;
        if le {
            proof {
                let nx = nm(u@, v@, x as int);
                assert forall|p: int| 0 <= p < mid + 1 implies lex_le(nm(u@, v@, #[trigger] s@[p] as int), n) && nm(u@, v@, s@[p] as int) != n by {
                    if p >= lo {
                        let np = nm(u@, v@, s@[p] as int);
                        if p < mid {
                            assert(lex_le(np, nx));
                            lemma_lex_trans(np, nx, n);
                            if np == n {
                                lemma_lex_antisym(nx, n);
                            }
                        }
                    }
                }
                lemma_halve(m, sz, (hi - (mid + 1)) as nat, it);
                it = it + 1;
            }
            lo = mid + 1;
        } else {
            proof {
                let nx = nm(u@, v@, x as int);
                lemma_lex_total(nx, n);
                assert forall|p: int| mid <= p < s@.len() implies lex_le(n, nm(u@, v@, #[trigger] s@[p] as int)) && nm(u@, v@, s@[p] as int) != n by {
                    if p < hi {
                        let np = nm(u@, v@, s@[p] as int);
                        if p > mid {
                            assert(lex_le(nx, np));
                            lemma_lex_trans(n, nx, np);
                            if np == n {
                                lemma_lex_antisym(nx, n);
                            }
                        } else {
                            if np == n {
                                lemma_lex_refl(n);
                            }
                        }
                    }
                }
                lemma_halve(m, sz, (mid - lo) as nat, it);
                it = it + 1;
            }
            hi = mid;
        }
    }
    proof {
        assert forall|x: int| 0 <= x < v@.len() implies #[trigger] att_name(u@, v@[x]) != n by {
            assert(s@.contains(x as usize));
            let p = choose|p: int| 0 <= p < s@.len() && s@[p] == x as usize;
            assert(nm(u@, v@, s@[p] as int) == att_name(u@, v@[x]));
        }
        assert(cost <= (clog(m) + 1) * (a1 - a0 + 4) + 1) by (nonlinear_arith)
            requires
                cost <= it * (a1 - a0 + 4) + 1,
                it <= clog(m) + 1,
                a1 - a0 + 4 >= 0,
        ;
    }
    (None, Ghost(cost))
}

/// Whether the name `t[a0..a1]` is in the sorted list `v` of names in `u`: `find_pos`, forgetting
/// where.
pub fn find_in(u: &[u32], v: &[Att], s: &[usize], t: &[u32], a0: usize, a1: usize) -> (r: (bool, Ghost<nat>))
    requires
        sorted_perm(u@, v@, s@, 0, v@.len() as int),
        spans_ok(u@, v@, 0, v@.len() as int),
        a0 <= a1 <= t@.len(),
    ensures
        r.0 == in_list(u@, v@, t@.subrange(a0 as int, a1 as int)),
        r.1@ <= (clog(v@.len() as nat) + 1) * (a1 - a0 + 4) + 1,
{
    let (p, c) = find_pos(u, v, s, t, a0, a1);
    (p.is_some(), c)
}

// --- References whose names are allowed -------------------------------------------------------------

/// The names a list `v` of names in `u` allows: when `neg`, those not in it (WFC Parsed Entity, No
/// External Entity References, No `<` in Attribute Values, with the names bound in the kind they
/// forbid); otherwise the predefined ones and those in it (WFC Entity Declared).
pub open spec fn lk(u: Seq<u32>, v: Seq<Att>, neg: bool) -> spec_fn(Seq<u32>) -> bool {
    |n: Seq<u32>| if neg { !in_list(u, v, n) } else { predefined_entity(n) || in_list(u, v, n) }
}

/// The names WFC Entity Declared allows when the internal subset declares the names of `v`: the
/// predefined ones and those.
pub open spec fn dn(t: Seq<u32>, v: Seq<Att>) -> spec_fn(Seq<u32>) -> bool {
    lk(t, v, false)
}

/// A [67] `Reference` is a reference with its name in `ok` exactly when it is a character
/// reference (`&#`) or its name is in `ok`.
pub proof fn lemma_ref_in(ok: spec_fn(Seq<u32>) -> bool, x: Seq<u32>)
    requires
        p_reference()(x),
    ensures
        ref_shape(x, 0x26),
        x[1] != 0x23 ==> p_entity_ref()(x) && p_name_grammar()(x.subrange(1, x.len() - 1)),
        reference_in(ok)(x) == (x[1] == 0x23 || ok(x.subrange(1, x.len() - 1))),
{
    lemma_reference_shape(x);
    reveal_strlit("&");
    reveal_strlit(";");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    assert(str("&") =~= seq![0x26u32]);
    assert(str(";") =~= seq![0x3Bu32]);
    let name = x.subrange(1, x.len() - 1);
    let named = |n: Seq<u32>| p_name_grammar()(n) && ok(n);
    lemma_delimited(str("&"), p_name_grammar(), str(";"), x);
    lemma_delimited(str("&"), named, str(";"), x);
    assert(entity_ref_in(ok) == cat(lit(str("&")), cat(named, lit(str(";")))));
    if p_char_ref()(x) {
        assert(str("&#") =~= seq![0x26u32, 0x23]);
        assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
        lemma_delimited(str("&#"), plus(class(pruvo_xml_spec::prolog::digit())), str(";"), x);
        lemma_delimited(str("&#x"), plus(class(pruvo_xml_spec::references::hex_digit())), str(";"), x);
        if x.len() >= 3 && x.subrange(0, 3) == str("&#x") {
            assert(x.subrange(0, 3)[1] == x[1]);
        } else {
            assert(x.subrange(0, 2)[1] == x[1]);
        }
        assert(x[1] == 0x23);
    }
    if p_name_grammar()(name) {
        lemma_name_grammar(name);
        assert(name[0] == x[1]);
    }
    if x[1] != 0x23 {
        assert(p_entity_ref()(x));
    }
}

/// One step of the unique split of a run of pieces `c | r`, where `r` holds only of
/// reference-shaped strings: the first character is an ordinary one, or it starts a reference
/// that ends at the first `;` (index `k`). As `interp::common::lemma_value_token`.
pub proof fn lemma_piece_token(c: spec_fn(u32) -> bool, r: Lang, s: Seq<u32>, k: int)
    requires
        forall|ch: u32| #[trigger] c(ch) ==> ch != 0x26,
        forall|x: Seq<u32>| #[trigger] r(x) ==> ref_shape(x, 0x26),
        s.len() > 0,
        s[0] == 0x26 ==> 1 <= k <= s.len(),
        s[0] == 0x26 ==> forall|j: int| 1 <= j < k ==> #[trigger] s[j] != 0x3B,
        s[0] == 0x26 && k < s.len() ==> s[k] == 0x3B,
    ensures
        in_star(alt(class(c), r), s) == if s[0] == 0x26 {
            k < s.len() && r(s.subrange(0, k + 1)) && in_star(alt(class(c), r), s.subrange(k + 1, s.len() as int))
        } else {
            c(s[0]) && in_star(alt(class(c), r), s.subrange(1, s.len() as int))
        },
{
    let p = alt(class(c), r);
    if in_star(p, s) {
        let i = choose|i: int| 1 <= i <= s.len() && #[trigger] p(s.subrange(0, i)) && in_star(p, s.subrange(i, s.len() as int));
        let piece = s.subrange(0, i);
        assert(piece[0] == s[0]);
        if class(c)(piece) {
            assert(i == 1);
            assert(c(s[0]));
        } else {
            assert(ref_shape(piece, 0x26));
            assert(piece[i - 1] == s[i - 1]);
            assert forall|j: int| 1 <= j < i - 1 implies s[j] != 0x3B by {
                assert(piece[j] == s[j]);
            }
            if k < i - 1 {
                assert(piece[k] == s[k]);
            }
            assert(k == i - 1);
            assert(s.subrange(0, k + 1) == piece);
        }
    }
    if s[0] == 0x26 {
        if k < s.len() && r(s.subrange(0, k + 1)) && in_star(p, s.subrange(k + 1, s.len() as int)) {
            assert(p(s.subrange(0, k + 1)));
        }
    } else if c(s[0]) && in_star(p, s.subrange(1, s.len() as int)) {
        assert(class(c)(s.subrange(0, 1)));
        assert(p(s.subrange(0, 1)));
    }
}

/// Whether `t[a0..a1]` is one of the predefined entity names.
pub fn is_predef(t: &[u32], a0: usize, a1: usize) -> (r: bool)
    requires
        a0 <= a1 <= t@.len(),
    ensures
        r == predefined_entity(t@.subrange(a0 as int, a1 as int)),
{
    let ghost n = t@.subrange(a0 as int, a1 as int);
    proof {
        reveal_strlit("amp");
        reveal_strlit("lt");
        reveal_strlit("gt");
        reveal_strlit("apos");
        reveal_strlit("quot");
        assert(str("amp") =~= seq![0x61u32, 0x6Du32, 0x70u32]);
        assert(str("lt") =~= seq![0x6Cu32, 0x74u32]);
        assert(str("gt") =~= seq![0x67u32, 0x74u32]);
        assert(str("apos") =~= seq![0x61u32, 0x70u32, 0x6Fu32, 0x73u32]);
        assert(str("quot") =~= seq![0x71u32, 0x75u32, 0x6Fu32, 0x74u32]);
    }
    let l = a1 - a0;
    if l == 2 {
        let r = (t[a0] == 0x6C || t[a0] == 0x67) && t[a0 + 1] == 0x74;
        proof {
            if r {
                if t[a0 as int] == 0x6C {
                    assert(n =~= seq![0x6Cu32, 0x74u32]);
                } else {
                    assert(n =~= seq![0x67u32, 0x74u32]);
                }
            } else {
                assert(n[0] == t@[a0 as int] && n[1] == t@[a0 + 1]);
                assert(n != seq![0x6Cu32, 0x74u32]);
                assert(n != seq![0x67u32, 0x74u32]);
            }
        }
        r
    } else if l == 3 {
        let r = t[a0] == 0x61 && t[a0 + 1] == 0x6D && t[a0 + 2] == 0x70;
        proof {
            if r {
                assert(n =~= seq![0x61u32, 0x6Du32, 0x70u32]);
            } else {
                assert(n[0] == t@[a0 as int] && n[1] == t@[a0 + 1] && n[2] == t@[a0 + 2]);
                assert(n != seq![0x61u32, 0x6Du32, 0x70u32]);
            }
        }
        r
    } else if l == 4 {
        let r1 = t[a0] == 0x61 && t[a0 + 1] == 0x70 && t[a0 + 2] == 0x6F && t[a0 + 3] == 0x73;
        let r2 = t[a0] == 0x71 && t[a0 + 1] == 0x75 && t[a0 + 2] == 0x6F && t[a0 + 3] == 0x74;
        proof {
            assert(n[0] == t@[a0 as int] && n[1] == t@[a0 + 1] && n[2] == t@[a0 + 2] && n[3] == t@[a0 + 3]);
            if r1 {
                assert(n =~= seq![0x61u32, 0x70u32, 0x6Fu32, 0x73u32]);
            } else {
                assert(n != seq![0x61u32, 0x70u32, 0x6Fu32, 0x73u32]);
            }
            if r2 {
                assert(n =~= seq![0x71u32, 0x75u32, 0x6Fu32, 0x74u32]);
            } else {
                assert(n != seq![0x71u32, 0x75u32, 0x6Fu32, 0x74u32]);
            }
        }
        r1 || r2
    } else {
        false
    }
}

/// The steps per character of the scans that look names up: `clog` of the number of names.
pub open spec fn rate(m: nat) -> nat {
    3 * (clog(m) + 2)
}

/// A run of pieces `t[b0..b1]` of an attribute value (ordinary characters of `c` and
/// references): whether it is also a run with every entity reference's name allowed by the list `v`
/// of names in `u` (`lk`).
/// At most `rate(|v|)` steps per character, plus one.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::too_many_arguments)]
pub fn value_names_ok(t: &[u32], u: &[u32], v: &[Att], s: &[usize], neg: bool, b0: usize, b1: usize, Ghost(c): Ghost<spec_fn(u32) -> bool>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        sorted_perm(u@, v@, s@, 0, v@.len() as int),
        spans_ok(u@, v@, 0, v@.len() as int),
        b0 <= b1 <= t@.len(),
        forall|ch: u32| #[trigger] c(ch) ==> ch != 0x26,
        in_star(alt(class(c), p_reference()), t@.subrange(b0 as int, b1 as int)),
    ensures
        r.0 == in_star(alt(class(c), reference_in(lk(u@, v@, neg))), t@.subrange(b0 as int, b1 as int)),
        r.1@ <= rate(v@.len() as nat) * (b1 - b0) + 1,
{
    let ghost ok = lk(u@, v@, neg);
    let ghost pp = alt(class(c), p_reference());
    let ghost po = alt(class(c), reference_in(ok));
    let ghost m = v@.len() as nat;
    let ghost rt = rate(m);
    proof {
        assert forall|x: Seq<u32>| #[trigger] p_reference()(x) implies ref_shape(x, 0x26) by {
            lemma_reference_shape(x);
        }
        assert forall|x: Seq<u32>| #[trigger] reference_in(ok)(x) implies ref_shape(x, 0x26) by {
            if entity_ref_in(ok)(x) {
                lemma_ref_in_sub(ok, x);
            }
            assert(p_reference()(x));
            lemma_reference_shape(x);
        }
    }
    let mut pos: usize = b0;
    let ghost mut cost: nat = 0;
    while pos < b1
        invariant
            sorted_perm(u@, v@, s@, 0, v@.len() as int),
            spans_ok(u@, v@, 0, v@.len() as int),
            b0 <= pos <= b1 <= t@.len(),
            ok == lk(u@, v@, neg),
            pp == alt(class(c), p_reference()),
            po == alt(class(c), reference_in(ok)),
            m == v@.len(),
            rt == rate(m),
            forall|ch: u32| #[trigger] c(ch) ==> ch != 0x26,
            forall|x: Seq<u32>| #[trigger] p_reference()(x) ==> ref_shape(x, 0x26),
            forall|x: Seq<u32>| #[trigger] reference_in(ok)(x) ==> ref_shape(x, 0x26),
            in_star(pp, t@.subrange(pos as int, b1 as int)),
            in_star(po, t@.subrange(b0 as int, b1 as int)) == in_star(po, t@.subrange(pos as int, b1 as int)),
            cost <= rt * (pos - b0),
        decreases b1 - pos,
    {
        let ghost w = t@.subrange(pos as int, b1 as int);
        let ch = t[pos];
        proof {
            assert(w[0] == ch);
        }
        if ch == 0x26 {
            let mut k = pos + 1;
            while k < b1 && t[k] != 0x3B
                invariant
                    pos < k <= b1 <= t@.len(),
                    forall|q: int| pos < q < k ==> #[trigger] t@[q] != 0x3B,
                decreases b1 - k,
            {
                k += 1;
            }
            proof {
                assert forall|j: int| 1 <= j < k - pos implies #[trigger] w[j] != 0x3B by {
                    assert(w[j] == t@[pos + j]);
                }
                if k < b1 {
                    assert(w[k - pos] == t@[k as int]);
                }
                lemma_piece_token(c, p_reference(), w, k - pos);
                lemma_piece_token(c, reference_in(ok), w, k - pos);
                assert(w.subrange(0, k - pos + 1) =~= t@.subrange(pos as int, k + 1));
                assert(w.subrange(k - pos + 1, w.len() as int) =~= t@.subrange(k + 1, b1 as int));
            }
            let ghost x = t@.subrange(pos as int, k + 1);
            proof {
                lemma_ref_in(ok, x);
                assert(x[1] == t@[pos + 1]);
                assert(x.subrange(1, x.len() - 1) =~= t@.subrange(pos + 1, k as int));
            }
            let ghost l = (k + 1 - pos) as nat;
            if t[pos + 1] != 0x23 {
                let pre = is_predef(t, pos + 1, k);
                let (found, Ghost(c1)) = find_in(u, v, s, t, pos + 1, k);
                let good = if neg {
                    !found
                } else {
                    pre || found
                };
                proof {
                    assert(l >= 3);
                    assert(c1 <= (clog(m) + 1) * (l + 2) + 1);
                    assert((k - pos) + c1 + 4 <= rt * l) by (nonlinear_arith)
                        requires
                            c1 <= (clog(m) + 1) * (l + 2) + 1,
                            rt == 3 * (clog(m) + 2),
                            l >= 3,
                            k - pos + 1 == l,
                    ;
                }
                if !good {
                    proof {
                        assert(k < b1);
                        assert(rt * (pos - b0) + rt * l <= rt * (b1 - b0)) by (nonlinear_arith)
                            requires
                                l == k + 1 - pos,
                                k + 1 <= b1,
                                b0 <= pos,
                        ;
                    }
                    return (false, Ghost(cost + (k - pos) as nat + c1 + 4));
                }
                proof {
                    cost = cost + (k - pos) as nat + c1 + 4;
                }
            } else {
                proof {
                    assert((k - pos) + 2 <= rt * l) by (nonlinear_arith)
                        requires
                            rt >= 6,
                            k - pos + 1 == l,
                            l >= 1,
                    ;
                    cost = cost + (k - pos) as nat + 2;
                }
            }
            proof {
                assert(rt * (pos - b0) + rt * l == rt * (k + 1 - b0)) by (nonlinear_arith)
                    requires
                        l == k + 1 - pos,
                ;
            }
            pos = k + 1;
        } else {
            proof {
                lemma_piece_token(c, p_reference(), w, 1);
                lemma_piece_token(c, reference_in(ok), w, 1);
                assert(w.subrange(1, w.len() as int) =~= t@.subrange(pos + 1, b1 as int));
                assert(rt * (pos - b0) + rt == rt * (pos + 1 - b0)) by (nonlinear_arith);
                cost = cost + 1;
            }
            pos += 1;
        }
    }
    proof {
        assert(t@.subrange(b1 as int, b1 as int).len() == 0);
    }
    (true, Ghost(cost + 1))
}

/// A reference with its name in `ok` is a [67] `Reference`.
pub proof fn lemma_ref_in_sub(ok: spec_fn(Seq<u32>) -> bool, x: Seq<u32>)
    requires
        entity_ref_in(ok)(x),
    ensures
        p_entity_ref()(x),
{
    let named = |n: Seq<u32>| p_name_grammar()(n) && ok(n);
    lemma_delimited(str("&"), named, str(";"), x);
    lemma_delimited(str("&"), p_name_grammar(), str(";"), x);
}

// --- Attribute values, attributes and tags with their references' names allowed ----------------------

/// A quotation mark.
pub open spec fn is_quote(c: u32) -> bool {
    c == 0x22 || c == 0x27
}

/// The first quotation mark in `w` from `i`, or the end.
pub open spec fn fq(w: Seq<u32>, i: int) -> int
    decreases w.len() - i,
{
    if i >= w.len() || i < 0 {
        w.len() as int
    } else if is_quote(w[i]) {
        i
    } else {
        fq(w, i + 1)
    }
}

pub proof fn lemma_fq(w: Seq<u32>, i: int)
    requires
        0 <= i <= w.len(),
    ensures
        i <= fq(w, i) <= w.len(),
        forall|k: int| i <= k < fq(w, i) ==> !is_quote(#[trigger] w[k]),
        fq(w, i) < w.len() ==> is_quote(w[fq(w, i)]),
    decreases w.len() - i,
{
    if i < w.len() && !is_quote(w[i]) {
        lemma_fq(w, i + 1);
    }
}

/// A reference with its name in `ok` is a [67] `Reference`, and an [10] `AttValue` with its
/// references' names in `ok` is an `AttValue`.
pub proof fn lemma_value_in_sub(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        sub_lang(reference_in(ok), p_reference()),
        sub_lang(att_value_in(ok), p_att_value()),
{
    assert forall|x: Seq<u32>| #[trigger] reference_in(ok)(x) implies p_reference()(x) by {
        if entity_ref_in(ok)(x) {
            lemma_ref_in_sub(ok, x);
        }
    }
    let dq = att_value_char_dquote();
    let sq = att_value_char_squote();
    let qd = lit(str("\""));
    let qs = lit(str("'"));
    assert(sub_lang(qd, qd));
    assert(sub_lang(qs, qs));
    assert(sub_lang(alt(class(dq), reference_in(ok)), alt(class(dq), p_reference())));
    assert(sub_lang(alt(class(sq), reference_in(ok)), alt(class(sq), p_reference())));
    assert forall|w: Seq<u32>| #[trigger] star(alt(class(dq), reference_in(ok)))(w) implies star(alt(class(dq), p_reference()))(w) by {
        lemma_star_sub(alt(class(dq), reference_in(ok)), alt(class(dq), p_reference()), w);
    }
    assert forall|w: Seq<u32>| #[trigger] star(alt(class(sq), reference_in(ok)))(w) implies star(alt(class(sq), p_reference()))(w) by {
        lemma_star_sub(alt(class(sq), reference_in(ok)), alt(class(sq), p_reference()), w);
    }
    lemma_cat_sub(star(alt(class(dq), reference_in(ok))), star(alt(class(dq), p_reference())), qd, qd);
    lemma_cat_sub(star(alt(class(sq), reference_in(ok))), star(alt(class(sq), p_reference())), qs, qs);
    lemma_cat_sub(qd, qd, cat(star(alt(class(dq), reference_in(ok))), qd), cat(star(alt(class(dq), p_reference())), qd));
    lemma_cat_sub(qs, qs, cat(star(alt(class(sq), reference_in(ok))), qs), cat(star(alt(class(sq), p_reference())), qs));
}

/// An [10] `AttValue` `y`: its quote, its body as a run of pieces, and the body again with the
/// references' names in `ok`.
pub proof fn lemma_value_in(ok: spec_fn(Seq<u32>) -> bool, y: Seq<u32>)
    requires
        p_att_value()(y),
    ensures
        y.len() >= 2,
        is_quote(y[0]),
        in_star(alt(class(value_char(false, y[0])), p_reference()), y.subrange(1, y.len() - 1)),
        att_value_in(ok)(y) == in_star(alt(class(value_char(false, y[0])), reference_in(ok)), y.subrange(1, y.len() - 1)),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    let dq = att_value_char_dquote();
    let sq = att_value_char_squote();
    assert(dq =~= value_char(false, 0x22));
    assert(sq =~= value_char(false, 0x27));
    lemma_delimited(str("\""), star(alt(class(dq), p_reference())), str("\""), y);
    lemma_delimited(str("'"), star(alt(class(sq), p_reference())), str("'"), y);
    lemma_delimited(str("\""), star(alt(class(dq), reference_in(ok))), str("\""), y);
    lemma_delimited(str("'"), star(alt(class(sq), reference_in(ok))), str("'"), y);
    assert(y.subrange(0, 1)[0] == y[0]);
}

/// A [25] `Eq` holds no quotation mark, and neither does a name.
pub proof fn lemma_no_quote_prefix(w: Seq<u32>, i1: int, i2: int)
    requires
        0 <= i1 <= i2 <= w.len(),
        p_name_grammar()(w.subrange(0, i1)),
        p_eq()(w.subrange(i1, i2)),
    ensures
        forall|k: int| 0 <= k < i2 ==> !is_quote(#[trigger] w[k]),
{
    crate::decls::lemma_name_class();
    reveal_strlit("=");
    assert(str("=") =~= seq![0x3Du32]);
    let g1 = lemma_mid(opt(p_s()), cat(lit(str("=")), opt(p_s())), w, i1, i2);
    let g2 = lemma_mid(lit(str("=")), opt(p_s()), w, g1, i2);
    if g1 > i1 {
        lemma_plus_class(space(), w.subrange(i1, g1));
    }
    if i2 > g2 {
        lemma_plus_class(space(), w.subrange(g2, i2));
    }
    assert forall|k: int| 0 <= k < i2 implies !is_quote(#[trigger] w[k]) by {
        if k < i1 {
            assert(w.subrange(0, i1)[k] == w[k]);
            assert(name_char()(w.subrange(0, i1)[k]));
        } else if k < g1 {
            assert(w.subrange(i1, g1)[k - i1] == w[k]);
        } else if k < g2 {
            assert(w.subrange(g1, g2)[k - g1] == w[k]);
        } else {
            assert(w.subrange(g2, i2)[k - g2] == w[k]);
        }
    }
}

/// An [41] `Attribute` `w`: its value starts at its first quotation mark, and its references'
/// names are in `ok` exactly when those of its value are.
pub proof fn lemma_attr_in(ok: spec_fn(Seq<u32>) -> bool, w: Seq<u32>)
    requires
        p_attribute()(w),
    ensures
        0 < fq(w, 0) < w.len(),
        p_att_value()(w.subrange(fq(w, 0), w.len() as int)),
        attribute_in(ok)(w) == att_value_in(ok)(w.subrange(fq(w, 0), w.len() as int)),
        w.len() >= 4,
{
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let i1 = lemma_mid(p_name_grammar(), cat(p_eq(), p_att_value()), w, 0, n);
    let i2 = lemma_mid(p_eq(), p_att_value(), w, i1, n);
    lemma_no_quote_prefix(w, i1, i2);
    lemma_value_in(ok, w.subrange(i2, n));
    assert(w.subrange(i2, n)[0] == w[i2]);
    lemma_fq(w, 0);
    if fq(w, 0) > i2 {
        assert(!is_quote(w[i2]));
    }
    assert(fq(w, 0) == i2);
    pruvo_xml_spec::interp::names::lemma_name_grammar(w.subrange(0, i1));
    reveal_strlit("=");
    assert(str("=") =~= seq![0x3Du32]);
    let g1 = lemma_mid(opt(p_s()), cat(lit(str("=")), opt(p_s())), w, i1, i2);
    let g2 = lemma_mid(lit(str("=")), opt(p_s()), w, g1, i2);
    lemma_value_in_sub(ok);
    let avi = att_value_in(ok);
    if attribute_in(ok)(w) {
        let j1 = lemma_mid(p_name_grammar(), cat(p_eq(), avi), w, 0, n);
        let j2 = lemma_mid(p_eq(), avi, w, j1, n);
        lemma_no_quote_prefix(w, j1, j2);
        lemma_value_in(ok, w.subrange(j2, n));
        assert(w.subrange(j2, n)[0] == w[j2]);
        if j2 < i2 {
            assert(!is_quote(w[j2]));
        }
        if j2 > i2 {
            assert(!is_quote(w[i2]));
        }
    }
    if avi(w.subrange(i2, n)) {
        lemma_cat_at(p_eq(), avi, w, i1, i2, n);
        lemma_cat_at(p_name_grammar(), cat(p_eq(), avi), w, 0, i1, n);
    }
}

/// `S Attribute`, with the attribute's references' names in `ok`.
pub open spec fn sa_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    cat(p_s(), attribute_in(ok))
}

/// These are `S Attribute` and runs of them.
pub proof fn lemma_sa_in_sub(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        sub_lang(attribute_in(ok), p_attribute()),
        sub_lang(sa_in(ok), s_attr()),
        sub_lang(star(sa_in(ok)), attributes()),
{
    lemma_value_in_sub(ok);
    assert(sub_lang(p_eq(), p_eq()));
    assert(sub_lang(p_name_grammar(), p_name_grammar()));
    assert(sub_lang(p_s(), p_s()));
    lemma_cat_sub(p_eq(), p_eq(), att_value_in(ok), p_att_value());
    lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(p_eq(), att_value_in(ok)), cat(p_eq(), p_att_value()));
    lemma_cat_sub(p_s(), p_s(), attribute_in(ok), p_attribute());
    assert forall|w: Seq<u32>| #[trigger] star(sa_in(ok))(w) implies attributes()(w) by {
        lemma_star_sub(sa_in(ok), s_attr(), w);
    }
}

/// The facts of attribute `x` from its boundary: white space, then the attribute.
pub proof fn lemma_att_spaces(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
    ensures
        0 <= bd(v, lo, m, x) < v[x].start < v[x].end <= t.len(),
        bd(v, lo, m, x + 1) == v[x].end,
        p_s()(t.subrange(bd(v, lo, m, x), v[x].start as int)),
        p_attribute()(t.subrange(v[x].start as int, v[x].end as int)),
        !space()(t[v[x].start as int]),
        forall|q: int| bd(v, lo, m, x) <= q < v[x].start ==> space()(#[trigger] t[q]),
{
    let b = bd(v, lo, m, x);
    let a = v[x];
    let ai = a.start as int;
    let ae = a.end as int;
    lemma_att_at(t, v, lo, hi, m, x);
    assert(att_ok(t, b, a));
    lemma_plus_class(space(), t.subrange(b, ai));
    assert forall|q: int| 0 <= q < t.subrange(b, ai).len() implies space()(#[trigger] t.subrange(b, ai)[q]) by {
        assert(t.subrange(b, ai)[q] == t[b + q]);
    }
    lemma_attribute_head(t.subrange(ai, ae));
    assert(t.subrange(ai, ae)[0] == t[ai]);
}

/// A run of `sa_in(ok)` from the boundary of attribute `x`, not empty: attribute `x` has its
/// references' names in `ok`, and the run goes on from its end.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_list_head(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int, e: int, ok: spec_fn(Seq<u32>) -> bool)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
        bd(v, lo, m, x) < e <= t.len(),
        in_star(sa_in(ok), t.subrange(bd(v, lo, m, x), e)),
    ensures
        v[x].end <= e,
        attribute_in(ok)(t.subrange(v[x].start as int, v[x].end as int)),
        in_star(sa_in(ok), t.subrange(v[x].end as int, e)),
{
    hide(atts_tile);
    lemma_sa_in_sub(ok);
    lemma_att_spaces(t, v, lo, hi, m, x);
    let b = bd(v, lo, m, x);
    let ai = v[x].start as int;
    let s = t.subrange(b, e);
    let i = choose|i: int| 1 <= i <= s.len() && #[trigger] sa_in(ok)(s.subrange(0, i)) && in_star(sa_in(ok), s.subrange(i, s.len() as int));
    assert(s.subrange(0, i) =~= t.subrange(b, b + i));
    assert(s.subrange(i, s.len() as int) =~= t.subrange(b + i, e));
    assert(s_attr()(t.subrange(b, b + i)));
    lemma_piece_one(t, v, lo, hi, m, x, b + i);
    let ae = b + i;
    let q = lemma_mid(p_s(), attribute_in(ok), t, b, ae);
    lemma_plus_class(space(), t.subrange(b, q));
    lemma_attribute_head(t.subrange(q, ae));
    assert(t.subrange(q, ae)[0] == t[q]);
    if q < ai {
        assert(space()(t[q]));
    } else if q > ai {
        assert(t.subrange(b, q)[ai - b] == t[ai]);
    }
}

/// Attribute `x` with its references' names in `ok`, followed by a run of `sa_in(ok)`: a run from
/// its boundary.
proof fn lemma_list_cons(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int, e: int, ok: spec_fn(Seq<u32>) -> bool)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
        v[x].end <= e <= t.len(),
        attribute_in(ok)(t.subrange(v[x].start as int, v[x].end as int)),
        in_star(sa_in(ok), t.subrange(v[x].end as int, e)),
    ensures
        in_star(sa_in(ok), t.subrange(bd(v, lo, m, x), e)),
{
    hide(atts_tile);
    lemma_att_spaces(t, v, lo, hi, m, x);
    let b = bd(v, lo, m, x);
    let ai = v[x].start as int;
    let ae = v[x].end as int;
    lemma_cat_at(p_s(), attribute_in(ok), t, b, ai, ae);
    let s = t.subrange(b, e);
    assert(s.subrange(0, ae - b) =~= t.subrange(b, ae));
    assert(s.subrange(ae - b, s.len() as int) =~= t.subrange(ae, e));
}

/// The attributes `v[x..y]` from boundary `x` to boundary `y` are a run of `S Attribute` with
/// their references' names in `ok` exactly when each is an attribute with them in `ok`.
pub proof fn lemma_list_in(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int, y: int, ok: spec_fn(Seq<u32>) -> bool)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x <= y <= hi,
        bd(v, lo, m, hi) <= t.len(),
    ensures
        in_star(sa_in(ok), t.subrange(bd(v, lo, m, x), bd(v, lo, m, y))) == forall|z: int|
            x <= z < y ==> #[trigger] attribute_in(ok)(t.subrange(v[z].start as int, v[z].end as int)),
    decreases y - x,
{
    hide(atts_tile);
    hide(attribute_in);
    hide(sa_in);
    lemma_bd_mono(t, v, lo, hi, m, x, y);
    lemma_bd_mono(t, v, lo, hi, m, y, hi);
    let e = bd(v, lo, m, y);
    if x < y {
        lemma_bd_mono(t, v, lo, hi, m, x + 1, y);
        lemma_bd_mono(t, v, lo, hi, m, x, x + 1);
        lemma_list_in(t, v, lo, hi, m, x + 1, y, ok);
        lemma_att_at(t, v, lo, hi, m, x);
        let w = t.subrange(v[x].start as int, v[x].end as int);
        if in_star(sa_in(ok), t.subrange(bd(v, lo, m, x), e)) {
            lemma_list_head(t, v, lo, hi, m, x, e, ok);
            assert forall|z: int| x <= z < y implies #[trigger] attribute_in(ok)(t.subrange(v[z].start as int, v[z].end as int)) by {
                if z > x {
                    assert(x + 1 <= z < y);
                }
            }
        }
        if attribute_in(ok)(w) && (forall|z: int| x + 1 <= z < y ==> #[trigger] attribute_in(ok)(t.subrange(v[z].start as int, v[z].end as int))) {
            lemma_list_cons(t, v, lo, hi, m, x, e, ok);
        }
        if !attribute_in(ok)(w) {
            assert(!attribute_in(ok)(t.subrange(v[x].start as int, v[x].end as int)));
        }
    } else {
        assert(t.subrange(bd(v, lo, m, x), e).len() == 0);
    }
}

/// [40] `STag` and [44] `EmptyElemTag` with their references' names in `ok` are tags whose
/// attribute lists are runs of `sa_in(ok)`.
pub proof fn lemma_in_forms(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        stag_in(ok) == tag_with(star(sa_in(ok)), seq![0x3Eu32]),
        empty_elem_tag_in(ok) == tag_with(star(sa_in(ok)), seq![0x2Fu32, 0x3Eu32]),
{
    reveal_strlit(">");
    reveal_strlit("/>");
    assert(str(">") =~= seq![0x3Eu32]);
    assert(str("/>") =~= seq![0x2Fu32, 0x3Eu32]);
}

/// A tag, with its attributes `v[lo..hi]`, has its references' names in `ok` exactly when each of
/// its attributes does.
pub proof fn lemma_tag_in(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int, ok: spec_fn(Seq<u32>) -> bool)
    requires
        tag_parts(t, i, m, v, lo, hi, cl, j),
    ensures
        tag_with(star(sa_in(ok)), cl)(t.subrange(i, j)) == forall|z: int|
            lo <= z < hi ==> #[trigger] attribute_in(ok)(t.subrange(v[z].start as int, v[z].end as int)),
{
    lemma_sa_in_sub(ok);
    lemma_tag_with(t, i, m, v, lo, hi, cl, j, star(sa_in(ok)));
    lemma_list_in(t, v, lo, hi, m, lo, hi, ok);
    assert(bd(v, lo, m, lo) == m);
}

/// Attribute `z` of a tag, scanned from its start to `k`, its first quotation mark: its value's
/// body is `t[k + 1..end - 1]`, a run of pieces, and the attribute has its references' names in
/// `ok` exactly when that body does.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_value_at(t: Seq<u32>, va: Seq<Att>, lo: int, hi: int, m: int, z: int, k: int, ok: spec_fn(Seq<u32>) -> bool)
    requires
        atts_tile(t, va, lo, hi, m),
        lo <= z < hi,
        va[z].start <= k <= va[z].end,
        forall|q: int| va[z].start <= q < k ==> !is_quote(#[trigger] t[q]),
        k < va[z].end ==> is_quote(t[k]),
    ensures
        0 <= bd(va, lo, m, z) < va[z].start,
        va[z].start + 4 <= va[z].end <= t.len(),
        k + 2 <= va[z].end,
        bd(va, lo, m, z + 1) == va[z].end,
        forall|ch: u32| #[trigger] value_char(false, t[k])(ch) ==> ch != 0x26,
        in_star(alt(class(value_char(false, t[k])), p_reference()), t.subrange(k + 1, va[z].end - 1)),
        attribute_in(ok)(t.subrange(va[z].start as int, va[z].end as int)) == in_star(
            alt(class(value_char(false, t[k])), reference_in(ok)),
            t.subrange(k + 1, va[z].end - 1),
        ),
{
    hide(atts_tile);
    lemma_att_spaces(t, va, lo, hi, m, z);
    let a = va[z];
    let w = t.subrange(a.start as int, a.end as int);
    lemma_attr_in(ok, w);
    lemma_fq(w, 0);
    let f = fq(w, 0);
    assert(w[f] == t[a.start + f]);
    if k - a.start > f {
        assert(!is_quote(t[a.start + f]));
    }
    if k < a.end {
        assert(w[k - a.start] == t[k]);
    }
    if k - a.start < f {
        assert(!is_quote(w[k - a.start]));
    }
    assert(k - a.start == f);
    assert(w.subrange(f, w.len() as int) =~= t.subrange(k, a.end as int));
    let y = t.subrange(k, a.end as int);
    lemma_value_in(ok, y);
    assert(y[0] == t[k]);
    assert(y.subrange(1, y.len() - 1) =~= t.subrange(k + 1, a.end - 1));
}

/// Whether each of the attributes `va[lo..hi]` of a tag, from `m`, has its references' names
/// allowed by `lk(u, v, neg)`. At most `rate(|v|) + 2` steps per character of the attribute list, plus
/// one.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(unused_variables)] // `m` and `q` are used by the contract and the proof only
#[allow(clippy::too_many_arguments)]
pub fn atts_names_ok(t: &[u32], va: &[Att], lo: usize, hi: usize, m: usize, u: &[u32], v: &[Att], s: &[usize], neg: bool) -> (r: (bool, Ghost<nat>))
    requires
        atts_tile(t@, va@, lo as int, hi as int, m as int),
        lo <= hi <= va@.len(),
        m <= t@.len(),
        bd(va@, lo as int, m as int, hi as int) <= t@.len(),
        sorted_perm(u@, v@, s@, 0, v@.len() as int),
        spans_ok(u@, v@, 0, v@.len() as int),
    ensures
        r.0 == forall|z: int|
            lo <= z < hi ==> #[trigger] attribute_in(lk(u@, v@, neg))(t@.subrange(va@[z].start as int, va@[z].end as int)),
        r.1@ <= (rate(v@.len() as nat) + 2) * (bd(va@, lo as int, m as int, hi as int) - m) + 1,
{
    hide(attribute_in);
    hide(atts_tile);
    hide(lk);
    hide(value_char);
    let ghost ok = lk(u@, v@, neg);
    let ghost rt = rate(v@.len() as nat);
    let mut z = lo;
    let ghost mut cost: nat = 0;
    proof {
        lemma_bd_mono(t@, va@, lo as int, hi as int, m as int, lo as int, hi as int);
        assert(bd(va@, lo as int, m as int, lo as int) == m);
    }
    while z < hi
        invariant
            atts_tile(t@, va@, lo as int, hi as int, m as int),
            bd(va@, lo as int, m as int, hi as int) <= t@.len(),
            sorted_perm(u@, v@, s@, 0, v@.len() as int),
            spans_ok(u@, v@, 0, v@.len() as int),
            lo <= z <= hi,
            ok == lk(u@, v@, neg),
            rt == rate(v@.len() as nat),
            forall|z2: int| lo <= z2 < z ==> #[trigger] attribute_in(ok)(t@.subrange(va@[z2].start as int, va@[z2].end as int)),
            m <= bd(va@, lo as int, m as int, z as int) <= bd(va@, lo as int, m as int, hi as int),
            cost <= (rt + 2) * (bd(va@, lo as int, m as int, z as int) - m),
        decreases hi - z,
    {
        proof {
            lemma_bd_mono(t@, va@, lo as int, hi as int, m as int, z as int + 1, hi as int);
            lemma_att_at(t@, va@, lo as int, hi as int, m as int, z as int);
        }
        let a = va[z];
        let ghost b = bd(va@, lo as int, m as int, z as int);
        let mut k = a.start;
        while k < a.end && t[k] != 0x22 && t[k] != 0x27
            invariant
                a.start <= k <= a.end <= t@.len(),
                forall|q: int| a.start <= q < k ==> !is_quote(#[trigger] t@[q]),
            decreases a.end - k,
        {
            k += 1;
        }
        proof {
            lemma_value_at(t@, va@, lo as int, hi as int, m as int, z as int, k as int, ok);
        }
        let q = t[k];
        let (good, Ghost(c1)) = value_names_ok(t, u, v, s, neg, k + 1, a.end - 1, Ghost(value_char(false, q)));
        proof {
            let add = (k - a.start + 1) + c1 + 2;
            assert(add <= (rt + 2) * (a.end - b)) by (nonlinear_arith)
                requires
                    add == (k - a.start + 1) + c1 + 2,
                    c1 <= rt * (a.end - 1 - (k + 1)) + 1,
                    b < a.start,
                    a.start + 4 <= a.end,
                    a.start <= k,
                    k + 2 <= a.end,
            ;
            assert((rt + 2) * (b - m) + (rt + 2) * (a.end - b) == (rt + 2) * (a.end - m)) by (nonlinear_arith);
        }
        if !good {
            proof {
                assert((rt + 2) * (a.end - m) <= (rt + 2) * (bd(va@, lo as int, m as int, hi as int) - m)) by (nonlinear_arith)
                    requires
                        a.end <= bd(va@, lo as int, m as int, hi as int),
                        m <= a.end,
                ;
            }
            return (false, Ghost(cost + (k - a.start + 1) as nat + c1 + 2));
        }
        proof {
            cost = cost + (k - a.start + 1) as nat + c1 + 2;
        }
        z += 1;
    }
    (true, Ghost(cost + 1))
}

} // verus!
