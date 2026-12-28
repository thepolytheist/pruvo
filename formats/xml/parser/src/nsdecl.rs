//! The names of a markup declaration that the namespace name rules restrict (Namespaces in XML 1.0
//! (Third Edition) §7, `nsnames::markupdecl_n`): for an item already known to match its production,
//! where its name slots are, and whether the names there are [4] `NCName`s or [7] `QName`s. The
//! slots of the `NCName` rule and of the `QName` rule are read in one pass.

use crate::lex::is_name_char;
#[cfg(verus_only)]
use crate::lex::longest_run;
use crate::lex::run_end;
use crate::nsname::name_in;
use crate::nsname::nc_name_at;
#[cfg(verus_only)]
use crate::nsname::{lemma_name_sub_run, lemma_name_subs, lemma_nl_of, name_sub, nl_of};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{entity_value_char_dquote, entity_value_char_squote, p_entity_value};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::entity_value_without_pe;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{entity_ref_in, reference_in};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::{
    entity_decl_with, entity_def_with, p_external_id, p_ndata_decl, pe_def_with,
};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::common::{starter, value_piece};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{ns_p_nc_name, ns_p_qname};
#[cfg(verus_only)]
use pruvo_xml_spec::notation::{p_notation_decl, p_public_id};
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::{
    entity_decl_n, entity_def_n, entity_value_n, names_of, ndata_decl_n, notation_decl_n, pe_def_n,
    pe_reference_n, pi_n,
};
#[cfg(verus_only)]
use pruvo_xml_spec::pi::{p_pi, p_pi_target, pi_content, xml_any_case};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::digit;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{
    hex_digit, p_char_ref, p_entity_ref, p_pe_reference, p_reference,
};
use vstd::prelude::*;

verus! {

// --- Processing instructions ----------------------------------------------------------------------

/// What follows a PI's target: white space and content, then `?>`. It starts outside the name
/// characters.
pub open spec fn pi_rest() -> Lang {
    cat(opt(cat(p_s(), pi_content())), lit(str("?>")))
}

/// The PI's split: `<?`, its target up to `k`, then `pi_rest`, for a target language `tl` that
/// holds only of `Name`s.
pub open spec fn pi_split(tl: Lang, w: Seq<u32>, k: int) -> bool {
    &&& 2 <= k <= w.len()
    &&& w[0] == 0x3C && w[1] == 0x3F
    &&& tl(w.subrange(2, k))
    &&& pi_rest()(w.subrange(k, w.len() as int))
}

/// `cat(lit("<?"), cat(cat(tl, R), L))` is `pi_split` at some `k`.
pub proof fn lemma_pi_split(tl: Lang, w: Seq<u32>)
    ensures
        cat(lit(str("<?")), cat(cat(tl, opt(cat(p_s(), pi_content()))), lit(str("?>"))))(w) == exists|k: int| #[trigger]
            pi_split(tl, w, k),
{
    reveal_strlit("<?");
    assert(str("<?") =~= seq![0x3Cu32, 0x3F]);
    let r = opt(cat(p_s(), pi_content()));
    let l = lit(str("?>"));
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    crate::seq::lemma_cat_lit(str("<?"), cat(cat(tl, r), l), w, 0, n);
    if cat(lit(str("<?")), cat(cat(tl, r), l))(w) {
        assert(w.subrange(0, 2)[0] == w[0] && w.subrange(0, 2)[1] == w[1]);
        let m = lemma_mid(cat(tl, r), l, w, 2, n);
        let k = lemma_mid(tl, r, w, 2, m);
        assert(pi_rest()(w.subrange(k, n))) by {
            let u = w.subrange(k, n);
            assert(u.subrange(0, m - k) =~= w.subrange(k, m));
            assert(u.subrange(m - k, u.len() as int) =~= w.subrange(m, n));
        }
        assert(pi_split(tl, w, k));
    }
    if exists|k: int| #[trigger] pi_split(tl, w, k) {
        let k = choose|k: int| #[trigger] pi_split(tl, w, k);
        let m = lemma_mid(r, l, w, k, n);
        assert(w.subrange(0, 2) =~= str("<?"));
        assert(cat(tl, r)(w.subrange(2, m))) by {
            let u = w.subrange(2, m);
            assert(u.subrange(0, k - 2) =~= w.subrange(2, k));
            assert(u.subrange(k - 2, u.len() as int) =~= w.subrange(k, m));
        }
        assert(cat(cat(tl, r), l)(w.subrange(2, n))) by {
            let u = w.subrange(2, n);
            assert(u.subrange(0, m - 2) =~= w.subrange(2, m));
            assert(u.subrange(m - 2, u.len() as int) =~= w.subrange(m, n));
        }
    }
}

/// A PI's split puts the end of its target at the end of the run of name characters after `<?`.
pub proof fn lemma_pi_split_at(tl: Lang, w: Seq<u32>, k: int)
    requires
        forall|s: Seq<u32>| #[trigger] tl(s) ==> p_name_grammar()(s),
        pi_split(tl, w, k),
    ensures
        longest_run(name_char(), w, 2, k),
        k + 2 <= w.len(),
{
    crate::decls::lemma_name_class();
    reveal_strlit("?>");
    assert(str("?>") =~= seq![0x3Fu32, 0x3E]);
    let n = w.len() as int;
    let tg = w.subrange(2, k);
    assert(p_name_grammar()(tg));
    assert forall|q: int| 2 <= q < k implies name_char()(#[trigger] w[q]) by {
        assert(tg[q - 2] == w[q]);
    }
    let u = w.subrange(k, n);
    let m = lemma_mid(opt(cat(p_s(), pi_content())), lit(str("?>")), w, k, n);
    assert(w.subrange(m, n) == str("?>"));
    if m > k {
        let x = w.subrange(k, m);
        let q = lemma_mid(p_s(), pi_content(), w, k, m);
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w.subrange(k, q));
        assert(w.subrange(k, q)[0] == w[k]);
    } else {
        assert(w.subrange(m, n)[0] == w[k]);
        assert(!name_char()(0x3Fu32)) by {
            reveal(pruvo_xml_spec::names::p_name_char);
        }
    }
}

/// **The PI `t[a..b]` with its target an [4] `NCName`** (`pi_n(NCName)`): the end of its target,
/// then the target's check. The `QName` rule reads no name of a PI (`pi_n(Name)` is `p_pi`). At most
/// `3 * (b - a) + 2` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
// `b` is read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn pi_names(t: &[u32], a: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        p_pi()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == pi_n(ns_p_nc_name())(t@.subrange(a as int, b as int)),
        r.1@ <= 3 * (b - a) + 2,
{
    let ghost w = t@.subrange(a as int, b as int);
    let ghost tn = minus(ns_p_nc_name(), xml_any_case());
    proof {
        lemma_pi_split(p_pi_target(), w);
        lemma_pi_split(tn, w);
        let k = choose|k: int| #[trigger] pi_split(p_pi_target(), w, k);
        lemma_pi_split_at(p_pi_target(), w, k);
        assert(a + 2 <= b);
        assert(w[0] == t@[a as int] && w[1] == t@[a + 1]);
    }
    let (e, Ghost(c0)) = run_end(t, a + 2, &is_name_char, Ghost(name_char()));
    proof {
        let k = choose|k: int| #[trigger] pi_split(p_pi_target(), w, k);
        lemma_pi_split_at(p_pi_target(), w, k);
        // The run in `w` ends where the run in `t` does.
        assert forall|q: int| 2 <= q < k implies name_char()(#[trigger] t@[a + q]) by {
            assert(w[q] == t@[a + q]);
        }
        assert(w[k] == t@[a + k]);
        assert(!name_char()(t@[a + k]));
        if e < a + k {
            assert(w[e - a] == t@[e as int]);
            assert(name_char()(w[e - a]));
        }
        if e > a + k {
            assert(name_char()(t@[a + k]));
        }
        assert(e == a + k);
        assert(w.subrange(2, k) =~= t@.subrange(a + 2, e as int));
    }
    let (ok, Ghost(c1)) = nc_name_at(t, a + 2, e);
    proof {
        let k = choose|k: int| #[trigger] pi_split(p_pi_target(), w, k);
        let tg = t@.subrange(a + 2, e as int);
        assert(pi_n(ns_p_nc_name()) == cat(lit(str("<?")), cat(cat(tn, opt(cat(p_s(), pi_content()))), lit(str("?>")))));
        assert(p_pi() == cat(lit(str("<?")), cat(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), lit(str("?>")))));
        if ok {
            assert(tn(tg));
            assert(pi_split(tn, w, k));
        }
        if pi_n(ns_p_nc_name())(w) {
            let k2 = choose|k2: int| #[trigger] pi_split(tn, w, k2);
            assert forall|s: Seq<u32>| #[trigger] tn(s) implies p_name_grammar()(s) by {
                pruvo_xml_spec::interp::namespaces::lemma_nc_name(s);
                pruvo_xml_spec::interp::names::lemma_name_grammar(s);
            }
            lemma_pi_split_at(tn, w, k2);
            assert(k2 == k);
        }
    }
    (ok, Ghost(c0 + c1 + 1))
}

// --- A head, white space, a name, then the rest ----------------------------------------------------

/// **`head S name rest` from `i`**, with the white space after the head ending at `s` and the name
/// characters after it ending at `n`: the head, some white space, the name in `nl`, then `r`.
pub proof fn lemma_hsn(h: Seq<u32>, nl: Lang, r: Lang, t: Seq<u32>, i: int, s: int, n: int, e: int)
    requires
        name_sub(nl),
        crate::element::starts_outside(r, name_char()),
        0 <= i,
        i + h.len() <= s <= n <= e <= t.len(),
        longest_run(space(), t, i + h.len(), s),
        longest_run(name_char(), t, s, n),
    ensures
        cat(lit(h), cat(p_s(), cat(nl, r)))(t.subrange(i, e)) == (t.subrange(i, i + h.len()) == h && s > i + h.len() && nl(
            t.subrange(s, n),
        ) && r(t.subrange(n, e))),
{
    lemma_name_sub_run(nl, r);
    crate::seq::lemma_cat_lit(h, cat(p_s(), cat(nl, r)), t, i, e);
    let k = i + h.len();
    assert(crate::element::all_in_class(p_s(), space())) by {
        assert forall|w: Seq<u32>, q: int| p_s()(w) && 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
            pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
        }
    }
    crate::seq::lemma_cat_run(p_s(), cat(nl, r), space(), t, k, s, e);
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), t.subrange(k, s));
    assert forall|q: int| 0 <= q < t.subrange(k, s).len() implies space()(#[trigger] t.subrange(k, s)[q]) by {
        assert(t.subrange(k, s)[q] == t[k + q]);
    }
    crate::seq::lemma_cat_run(nl, r, name_char(), t, s, n, e);
}

/// The ends of the white space after a head of length `hl` at `i` and of the name after it. At most
/// `2 * (n - i) + 2` steps.
pub fn head_name(t: &[u32], i: usize, hl: usize) -> (r: (usize, usize, Ghost<nat>))
    requires
        i + hl <= t@.len(),
    ensures
        longest_run(space(), t@, i + hl, r.0 as int),
        longest_run(name_char(), t@, r.0 as int, r.1 as int),
        r.2@ <= 2 * (r.1 - i) + 2,
{
    let _n = t.len();
    let (s, Ghost(c0)) = run_end(t, i + hl, &is_space, Ghost(space()));
    let (n, Ghost(c1)) = run_end(t, s, &is_name_char, Ghost(name_char()));
    (s, n, Ghost(c0 + c1))
}

// --- Notation declarations and parameter-entity references -------------------------------------------

/// What follows a notation declaration's name.
pub open spec fn notation_rest() -> Lang {
    cat(p_s(), cat(alt(p_external_id(), p_public_id()), cat(opt(p_s()), lit(str(">")))))
}

/// **The notation declaration `t[a..b]` with its name an [4] `NCName`** (`notation_decl_n(NCName)`).
/// At most `3 * (b - a) + 3` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
// `b` is read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn notation_names(t: &[u32], a: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        p_notation_decl()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == notation_decl_n(ns_p_nc_name())(t@.subrange(a as int, b as int)),
        r.1@ <= 3 * (b - a) + 3,
{
    let ghost h = str("<!NOTATION");
    proof {
        reveal_strlit("<!NOTATION");
        assert(h.len() == 10);
        crate::seq::lemma_cat_lit(h, cat(p_s(), cat(p_name_grammar(), notation_rest())), t@, a as int, b as int);
    }
    let (s, n, Ghost(c0)) = head_name(t, a, 10);
    proof {
        lemma_name_subs();
        lemma_notation_rest_starts();
        lemma_hsn(h, p_name_grammar(), notation_rest(), t@, a as int, s as int, n as int, b as int);
        lemma_hsn(h, ns_p_nc_name(), notation_rest(), t@, a as int, s as int, n as int, b as int);
    }
    let (ok, Ghost(c1)) = nc_name_at(t, s, n);
    (ok, Ghost(c0 + c1 + 1))
}

/// What follows a notation declaration's name starts with white space.
proof fn lemma_notation_rest_starts()
    ensures
        crate::element::starts_outside(notation_rest(), name_char()),
{
    crate::decls::lemma_name_class();
    assert forall|w: Seq<u32>| #[trigger] notation_rest()(w) implies w.len() >= 1 && !name_char()(w[0]) by {
        let n = w.len() as int;
        assert(w.subrange(0, n) =~= w);
        let q = lemma_mid(p_s(), cat(alt(p_external_id(), p_public_id()), cat(opt(p_s()), lit(str(">")))), w, 0, n);
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w.subrange(0, q));
        assert(w.subrange(0, q)[0] == w[0]);
    }
}

/// **The parameter-entity reference `t[a..b]` with its name an [4] `NCName`**
/// (`pe_reference_n(NCName)`): its name is everything between `%` and `;`. At most `b - a + 1`
/// steps.
#[verifier::spinoff_prover]
pub fn peref_names(t: &[u32], a: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        p_pe_reference()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == pe_reference_n(ns_p_nc_name())(t@.subrange(a as int, b as int)),
        r.1@ <= b - a + 1,
{
    let ghost w = t@.subrange(a as int, b as int);
    proof {
        reveal_strlit("%");
        reveal_strlit(";");
        assert(str("%") =~= seq![0x25u32]);
        assert(str(";") =~= seq![0x3Bu32]);
        lemma_peref_parts(p_name_grammar(), w);
        lemma_peref_parts(ns_p_nc_name(), w);
        assert(w.subrange(1, w.len() - 1) =~= t@.subrange(a + 1, b - 1));
    }
    let (ok, Ghost(c)) = nc_name_at(t, a + 1, b - 1);
    (ok, Ghost(c))
}

/// `%name;` with the name in `nl`: the name is what lies between the first and the last character.
proof fn lemma_peref_parts(nl: Lang, w: Seq<u32>)
    ensures
        cat(lit(str("%")), cat(nl, lit(str(";"))))(w) == (w.len() >= 2 && w[0] == 0x25 && w[w.len() - 1] == 0x3B && nl(
            w.subrange(1, w.len() - 1),
        )),
{
    reveal_strlit("%");
    reveal_strlit(";");
    assert(str("%") =~= seq![0x25u32]);
    assert(str(";") =~= seq![0x3Bu32]);
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    crate::seq::lemma_cat_lit(str("%"), cat(nl, lit(str(";"))), w, 0, n);
    if cat(lit(str("%")), cat(nl, lit(str(";"))))(w) {
        assert(w.subrange(0, 1)[0] == w[0]);
        let q = lemma_mid(nl, lit(str(";")), w, 1, n);
        assert(w.subrange(q, n) == str(";"));
        assert(q == n - 1);
        assert(w.subrange(q, n)[0] == w[n - 1]);
    }
    if w.len() >= 2 && w[0] == 0x25 && w[w.len() - 1] == 0x3B && nl(w.subrange(1, w.len() - 1)) {
        assert(w.subrange(0, 1) =~= str("%"));
        assert(w.subrange(n - 1, n) =~= str(";"));
        assert(cat(nl, lit(str(";")))(w.subrange(1, n))) by {
            let u = w.subrange(1, n);
            assert(u.subrange(0, n - 2) =~= w.subrange(1, n - 1));
            assert(u.subrange(n - 2, u.len() as int) =~= w.subrange(n - 1, n));
        }
    }
}

// --- References in a value -----------------------------------------------------------------------------

/// The pieces of a value whose entity references have names in `NCName`: characters in `c`, and
/// [67] `Reference`s with their entity names in `NCName` (`entities::reference_in`).
pub open spec fn piece_n(c: spec_fn(u32) -> bool) -> Lang {
    alt(class(c), reference_in(names_of(ns_p_nc_name())))
}

/// `o name ;` with the name in `nl`: the name is what lies between the first and the last
/// character.
pub proof fn lemma_named_parts(o: u32, nl: Lang, w: Seq<u32>)
    ensures
        cat(lit(seq![o]), cat(nl, lit(seq![0x3Bu32])))(w) == (w.len() >= 2 && w[0] == o && w[w.len() - 1] == 0x3B && nl(
            w.subrange(1, w.len() - 1),
        )),
{
    let n = w.len() as int;
    let sc = seq![0x3Bu32];
    assert(w.subrange(0, n) =~= w);
    crate::seq::lemma_cat_lit(seq![o], cat(nl, lit(sc)), w, 0, n);
    if cat(lit(seq![o]), cat(nl, lit(sc)))(w) {
        assert(w.subrange(0, 1)[0] == w[0]);
        let q = lemma_mid(nl, lit(sc), w, 1, n);
        assert(w.subrange(q, n) == sc);
        assert(q == n - 1);
        assert(w.subrange(q, n)[0] == w[n - 1]);
    }
    if w.len() >= 2 && w[0] == o && w[w.len() - 1] == 0x3B && nl(w.subrange(1, w.len() - 1)) {
        assert(w.subrange(0, 1) =~= seq![o]);
        assert(w.subrange(n - 1, n) =~= sc);
        assert(cat(nl, lit(sc))(w.subrange(1, n))) by {
            let u = w.subrange(1, n);
            assert(u.subrange(0, n - 2) =~= w.subrange(1, n - 1));
            assert(u.subrange(n - 2, u.len() as int) =~= w.subrange(n - 1, n));
        }
    }
}

/// A [67] `Reference` with its entity name in `NCName`: a character reference (`&#`), or an
/// entity reference whose name, between `&` and `;`, is an `NCName`.
pub proof fn lemma_ref_n(x: Seq<u32>)
    requires
        p_reference()(x),
    ensures
        x.len() >= 3,
        x[1] != 0x23 ==> p_name_grammar()(x.subrange(1, x.len() - 1)),
        reference_in(names_of(ns_p_nc_name()))(x) == (x[1] == 0x23 || ns_p_nc_name()(x.subrange(1, x.len() - 1))),
{
    reveal_strlit("&");
    reveal_strlit(";");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    assert(str("&") =~= seq![0x26u32]);
    assert(str(";") =~= seq![0x3Bu32]);
    assert(str("&#") =~= seq![0x26u32, 0x23]);
    assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
    pruvo_xml_spec::interp::references::lemma_reference_shape(x);
    let n = x.len() as int;
    assert(x.subrange(0, n) =~= x);
    let ok = names_of(ns_p_nc_name());
    let inner = |s: Seq<u32>| p_name_grammar()(s) && ok(s);
    lemma_named_parts(0x26, p_name_grammar(), x);
    lemma_named_parts(0x26, inner, x);
    if p_char_ref()(x) {
        if cat(lit(str("&#")), cat(plus(class(digit())), lit(str(";"))))(x) {
            crate::seq::lemma_cat_lit(str("&#"), cat(plus(class(digit())), lit(str(";"))), x, 0, n);
            assert(x.subrange(0, 2)[1] == x[1]);
        } else {
            crate::seq::lemma_cat_lit(str("&#x"), cat(plus(class(hex_digit())), lit(str(";"))), x, 0, n);
            assert(x.subrange(0, 3)[1] == x[1]);
        }
    } else {
        assert(p_entity_ref()(x));
        let nm = x.subrange(1, n - 1);
        pruvo_xml_spec::interp::names::lemma_name_grammar(nm);
        assert(nm[0] == x[1]);
        assert(x[1] != 0x23) by {
            reveal(pruvo_xml_spec::names::p_name_start_char);
        }
        if p_char_ref()(x) {
            assert(false);
        }
    }
    if x[1] == 0x23 {
        if !p_char_ref()(x) {
            assert(p_entity_ref()(x));
            let nm = x.subrange(1, n - 1);
            pruvo_xml_spec::interp::names::lemma_name_grammar(nm);
            assert(nm[0] == x[1]);
            assert(false) by {
                reveal(pruvo_xml_spec::names::p_name_start_char);
            }
        }
    }
}

/// `lemma_value_token` for `piece_n`: a reference of `piece_n` is a reference, so it ends at the
/// first `;`.
pub proof fn lemma_value_token_n(c: spec_fn(u32) -> bool, s: Seq<u32>, k: int)
    requires
        forall|ch: u32| #[trigger] c(ch) ==> ch != 0x26,
        s.len() > 0,
        1 <= k <= s.len(),
        forall|j: int| 1 <= j < k ==> #[trigger] s[j] != 0x3B,
        k < s.len() ==> s[k] == 0x3B,
    ensures
        in_star(piece_n(c), s) == if s[0] == 0x26 {
            k < s.len() && reference_in(names_of(ns_p_nc_name()))(s.subrange(0, k + 1)) && in_star(
                piece_n(c),
                s.subrange(k + 1, s.len() as int),
            )
        } else {
            c(s[0]) && in_star(piece_n(c), s.subrange(1, s.len() as int))
        },
{
    let p = piece_n(c);
    let rn = reference_in(names_of(ns_p_nc_name()));
    if in_star(p, s) {
        let i = choose|i: int| 1 <= i <= s.len() && #[trigger] p(s.subrange(0, i)) && in_star(p, s.subrange(i, s.len() as int));
        let piece = s.subrange(0, i);
        assert(piece[0] == s[0]);
        if class(c)(piece) {
            assert(i == 1);
            assert(s.subrange(1, s.len() as int) == s.subrange(i, s.len() as int));
        } else {
            assert(rn(piece));
            assert(p_reference()(piece)) by {
                reveal_strlit("&");
                reveal_strlit(";");
                let n = piece.len() as int;
                if entity_ref_in(names_of(ns_p_nc_name()))(piece) {
                    let inner = |x: Seq<u32>| p_name_grammar()(x) && names_of(ns_p_nc_name())(x);
                    assert(str("&") =~= seq![0x26u32]);
                    assert(str(";") =~= seq![0x3Bu32]);
                    lemma_named_parts(0x26, inner, piece);
                    lemma_named_parts(0x26, p_name_grammar(), piece);
                }
            }
            pruvo_xml_spec::interp::references::lemma_reference_shape(piece);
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
        if k < s.len() && rn(s.subrange(0, k + 1)) && in_star(p, s.subrange(k + 1, s.len() as int)) {
            assert(p(s.subrange(0, k + 1)));
        }
    } else if c(s[0]) && in_star(p, s.subrange(1, s.len() as int)) {
        assert(class(c)(s.subrange(0, 1)));
        assert(p(s.subrange(0, 1)));
    }
}

/// **The entity references of the value body `t[a..b]` have [4] `NCName`s** (`in_star(piece_n(c))`),
/// for a body already known to be a run of `value_piece(false, c)`: each reference ends at its
/// first `;`, and an entity reference's name lies between `&` and `;`. At most `5 * (b - a) + 1`
/// steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn value_names(t: &[u32], a: usize, b: usize, Ghost(c): Ghost<spec_fn(u32) -> bool>) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        forall|ch: u32| #[trigger] c(ch) ==> ch != 0x26,
        in_star(value_piece(false, c), t@.subrange(a as int, b as int)),
    ensures
        r.0 == in_star(piece_n(c), t@.subrange(a as int, b as int)),
        r.1@ <= 5 * (b - a) + 1,
{
    let mut ok = true;
    let mut pos = a;
    let ghost mut cost: int = 0;
    proof {
        assert forall|ch: u32| #[trigger] c(ch) implies !starter(false, ch) by {}
    }
    while pos < b
        invariant
            a <= pos <= b <= t@.len(),
            forall|ch: u32| #[trigger] c(ch) ==> ch != 0x26,
            forall|ch: u32| #[trigger] c(ch) ==> !starter(false, ch),
            in_star(value_piece(false, c), t@.subrange(pos as int, b as int)),
            in_star(piece_n(c), t@.subrange(a as int, b as int)) == (ok && in_star(piece_n(c), t@.subrange(pos as int, b as int))),
            0 <= cost <= 5 * (pos - a),
        decreases b - pos,
    {
        let ghost s = t@.subrange(pos as int, b as int);
        proof {
            assert(s[0] == t@[pos as int]);
        }
        if t[pos] == 0x26 {
            let (k0, Ghost(c0)) = crate::lex::first_of(t, pos + 1, 0x3B);
            let k = if k0 < b { k0 } else { b };
            proof {
                assert forall|j: int| 1 <= j < k - pos implies #[trigger] s[j] != 0x3B by {
                    assert(s[j] == t@[pos + j]);
                }
                if k < b {
                    assert(s[k - pos] == t@[k as int]);
                }
                pruvo_xml_spec::interp::common::lemma_value_token(false, c, s, k - pos);
                lemma_value_token_n(c, s, k - pos);
                assert(k < b);
                assert(s.subrange(0, k - pos + 1) =~= t@.subrange(pos as int, k + 1));
                assert(s.subrange(k - pos + 1, s.len() as int) =~= t@.subrange(k + 1, b as int));
                lemma_ref_n(t@.subrange(pos as int, k + 1));
                assert(t@.subrange(pos as int, k + 1)[1] == t@[pos + 1]);
                assert(t@.subrange(pos as int, k + 1).subrange(1, k - pos) =~= t@.subrange(pos + 1, k as int));
            }
            if t[pos + 1] == 0x23 {
                proof {
                    cost = cost + c0 + 1;
                }
            } else {
                let (nok, Ghost(c1)) = nc_name_at(t, pos + 1, k);
                ok = ok && nok;
                proof {
                    cost = cost + c0 + c1 + 1;
                }
            }
            pos = k + 1;
        } else {
            proof {
                lemma_starts_amp_ref();
                lemma_piece_char(c, p_reference(), s);
                lemma_piece_char(c, reference_in(names_of(ns_p_nc_name())), s);
                assert(value_piece(false, c) == alt(class(c), p_reference()));
                assert(s.subrange(1, s.len() as int) =~= t@.subrange(pos + 1, b as int));
                cost = cost + 1;
            }
            pos += 1;
        }
    }
    proof {
        assert(t@.subrange(b as int, b as int) =~= Seq::<u32>::empty());
    }
    (ok, Ghost((cost + 1) as nat))
}

/// The pieces of a run of `alt(class(c), r)`, with `r`'s strings starting with `&` and `c` not
/// holding of `&`: a first character other than `&` is a piece by itself.
pub proof fn lemma_piece_char(c: spec_fn(u32) -> bool, r: Lang, s: Seq<u32>)
    requires
        forall|ch: u32| #[trigger] c(ch) ==> ch != 0x26,
        forall|w: Seq<u32>| #[trigger] r(w) ==> w.len() >= 1 && w[0] == 0x26,
        s.len() > 0,
        s[0] != 0x26,
    ensures
        in_star(alt(class(c), r), s) == (c(s[0]) && in_star(alt(class(c), r), s.subrange(1, s.len() as int))),
{
    let p = alt(class(c), r);
    if in_star(p, s) {
        let i = choose|i: int| 1 <= i <= s.len() && #[trigger] p(s.subrange(0, i)) && in_star(p, s.subrange(i, s.len() as int));
        let piece = s.subrange(0, i);
        assert(piece[0] == s[0]);
        assert(class(c)(piece));
        assert(i == 1);
    }
    if c(s[0]) && in_star(p, s.subrange(1, s.len() as int)) {
        assert(class(c)(s.subrange(0, 1)));
        assert(p(s.subrange(0, 1)));
    }
}

/// References, with any entity names, start with `&`.
pub proof fn lemma_starts_amp_ref()
    ensures
        forall|w: Seq<u32>| #[trigger] p_reference()(w) ==> w.len() >= 1 && w[0] == 0x26,
        forall|w: Seq<u32>| #[trigger] reference_in(names_of(ns_p_nc_name()))(w) ==> w.len() >= 1 && w[0] == 0x26,
{
    assert forall|w: Seq<u32>| #[trigger] p_reference()(w) implies w.len() >= 1 && w[0] == 0x26 by {
        pruvo_xml_spec::interp::references::lemma_reference_shape(w);
    }
    assert forall|w: Seq<u32>| #[trigger] reference_in(names_of(ns_p_nc_name()))(w) implies w.len() >= 1 && w[0] == 0x26 by {
        reveal_strlit("&");
        reveal_strlit(";");
        assert(str("&") =~= seq![0x26u32]);
        assert(str(";") =~= seq![0x3Bu32]);
        if entity_ref_in(names_of(ns_p_nc_name()))(w) {
            let inner = |x: Seq<u32>| p_name_grammar()(x) && names_of(ns_p_nc_name())(x);
            lemma_named_parts(0x26, inner, w);
        } else {
            pruvo_xml_spec::interp::references::lemma_reference_shape(w);
        }
    }
}

// --- Entity values -----------------------------------------------------------------------------------

/// `o body c` with the body in `nl`: the body is what lies between the first and the last character.
pub proof fn lemma_wrapped(o: u32, c: u32, nl: Lang, w: Seq<u32>)
    ensures
        cat(lit(seq![o]), cat(nl, lit(seq![c])))(w) == (w.len() >= 2 && w[0] == o && w[w.len() - 1] == c && nl(
            w.subrange(1, w.len() - 1),
        )),
{
    let n = w.len() as int;
    let sc = seq![c];
    assert(w.subrange(0, n) =~= w);
    crate::seq::lemma_cat_lit(seq![o], cat(nl, lit(sc)), w, 0, n);
    if cat(lit(seq![o]), cat(nl, lit(sc)))(w) {
        assert(w.subrange(0, 1)[0] == w[0]);
        let q = lemma_mid(nl, lit(sc), w, 1, n);
        assert(w.subrange(q, n) == sc);
        assert(q == n - 1);
        assert(w.subrange(q, n)[0] == w[n - 1]);
    }
    if w.len() >= 2 && w[0] == o && w[w.len() - 1] == c && nl(w.subrange(1, w.len() - 1)) {
        assert(w.subrange(0, 1) =~= seq![o]);
        assert(w.subrange(n - 1, n) =~= sc);
        assert(cat(nl, lit(sc))(w.subrange(1, n))) by {
            let u = w.subrange(1, n);
            assert(u.subrange(0, n - 2) =~= w.subrange(1, n - 1));
            assert(u.subrange(n - 2, u.len() as int) =~= w.subrange(n - 1, n));
        }
    }
}

/// A language that ends at one place from `p` (`one_end` at `e`), and any part of it followed by
/// `tl`, split there.
pub proof fn lemma_end_split(d: Lang, d2: Lang, tl: Lang, t: Seq<u32>, p: int, e: usize, b: int)
    requires
        crate::lex::one_end(d, t, p, Some(e)),
        0 <= p,
        forall|s: Seq<u32>| #[trigger] d2(s) ==> d(s),
        p <= b <= t.len(),
    ensures
        cat(d2, tl)(t.subrange(p, b)) == (e <= b && d2(t.subrange(p, e as int)) && tl(t.subrange(e as int, b))),
{
    let ei = e as int;
    assert(p <= ei <= t.len());
    if cat(d2, tl)(t.subrange(p, b)) {
        let q = lemma_mid(d2, tl, t, p, b);
        assert(d(t.subrange(p, q)));
    }
    if ei <= b && d2(t.subrange(p, ei)) && tl(t.subrange(ei, b)) {
        let u = t.subrange(p, b);
        assert(u.subrange(0, ei - p) =~= t.subrange(p, ei));
        assert(u.subrange(ei - p, u.len() as int) =~= t.subrange(ei, b));
    }
}

/// The entity values of the internal subset (`dtd::entity_value_without_pe`) and their names form
/// (`nsnames::entity_value_n`) are [9] `EntityValue`s.
pub proof fn lemma_ev_subs()
    ensures
        forall|s: Seq<u32>| #[trigger] entity_value_n(ns_p_nc_name())(s) ==> entity_value_without_pe()(s),
        forall|s: Seq<u32>| #[trigger] entity_value_without_pe()(s) ==> p_entity_value()(s),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    lemma_starts_amp_ref();
    assert forall|s: Seq<u32>| #[trigger] entity_value_n(ns_p_nc_name())(s) implies entity_value_without_pe()(s) by {
        let q = s[0];
        let c = if q == 0x22 { entity_value_char_dquote() } else { entity_value_char_squote() };
        lemma_wrapped(0x22, 0x22, star(piece_n(entity_value_char_dquote())), s);
        lemma_wrapped(0x27, 0x27, star(piece_n(entity_value_char_squote())), s);
        lemma_wrapped(0x22, 0x22, star(alt(class(entity_value_char_dquote()), p_reference())), s);
        lemma_wrapped(0x27, 0x27, star(alt(class(entity_value_char_squote()), p_reference())), s);
        let body = s.subrange(1, s.len() - 1);
        lemma_star_sub_n(c, body);
    }
    assert forall|s: Seq<u32>| #[trigger] entity_value_without_pe()(s) implies p_entity_value()(s) by {
        let q = s[0];
        let c = if q == 0x22 { entity_value_char_dquote() } else { entity_value_char_squote() };
        lemma_wrapped(0x22, 0x22, star(alt(class(entity_value_char_dquote()), p_reference())), s);
        lemma_wrapped(0x27, 0x27, star(alt(class(entity_value_char_squote()), p_reference())), s);
        lemma_wrapped(0x22, 0x22, star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))), s);
        lemma_wrapped(0x27, 0x27, star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))), s);
        let body = s.subrange(1, s.len() - 1);
        assert(crate::seq::sub_lang(alt(class(c), p_reference()), alt(class(c), alt(p_pe_reference(), p_reference()))));
        crate::seq::lemma_star_sub(alt(class(c), p_reference()), alt(class(c), alt(p_pe_reference(), p_reference())), body);
    }
}

/// A run of `piece_n(c)` is a run of `value_piece(false, c)`.
pub proof fn lemma_star_sub_n(c: spec_fn(u32) -> bool, s: Seq<u32>)
    ensures
        in_star(piece_n(c), s) ==> in_star(alt(class(c), p_reference()), s),
{
    assert(crate::seq::sub_lang(piece_n(c), alt(class(c), p_reference()))) by {
        assert forall|w: Seq<u32>| #[trigger] piece_n(c)(w) implies alt(class(c), p_reference())(w) by {
            if reference_in(names_of(ns_p_nc_name()))(w) && !p_char_ref()(w) {
                reveal_strlit("&");
                reveal_strlit(";");
                assert(str("&") =~= seq![0x26u32]);
                assert(str(";") =~= seq![0x3Bu32]);
                let inner = |x: Seq<u32>| p_name_grammar()(x) && names_of(ns_p_nc_name())(x);
                lemma_named_parts(0x26, inner, w);
                lemma_named_parts(0x26, p_name_grammar(), w);
            }
        }
    }
    if in_star(piece_n(c), s) {
        crate::seq::lemma_star_sub(piece_n(c), alt(class(c), p_reference()), s);
    }
}

/// **The entity value `t[p..e]` of the internal subset with its entity references' names [4]
/// `NCName`s** (`entity_value_n(NCName)`): its quotes, then the references of its body
/// (`value_names`). At most `5 * (e - p) + 2` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn ev_names(t: &[u32], p: usize, e: usize) -> (r: (bool, Ghost<nat>))
    requires
        p <= e <= t@.len(),
        entity_value_without_pe()(t@.subrange(p as int, e as int)),
    ensures
        r.0 == entity_value_n(ns_p_nc_name())(t@.subrange(p as int, e as int)),
        r.1@ <= 5 * (e - p) + 2,
{
    let ghost w = t@.subrange(p as int, e as int);
    let ghost evd = entity_value_char_dquote();
    let ghost evs = entity_value_char_squote();
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        lemma_wrapped(0x22, 0x22, star(alt(class(evd), p_reference())), w);
        lemma_wrapped(0x27, 0x27, star(alt(class(evs), p_reference())), w);
        lemma_wrapped(0x22, 0x22, star(piece_n(evd)), w);
        lemma_wrapped(0x27, 0x27, star(piece_n(evs)), w);
        assert(w[0] == t@[p as int]);
        assert(w.subrange(1, w.len() - 1) =~= t@.subrange(p + 1, e - 1));
        assert(value_piece(false, evd) == alt(class(evd), p_reference()));
        assert(value_piece(false, evs) == alt(class(evs), p_reference()));
    }
    let q = t[p];
    let (ok, Ghost(c)) = if q == 0x22 {
        value_names(t, p + 1, e - 1, Ghost(evd))
    } else {
        value_names(t, p + 1, e - 1, Ghost(evs))
    };
    (ok, Ghost(c + 1))
}

// --- Entity declarations ---------------------------------------------------------------------------

/// `S? '>'`, the end of a declaration.
pub open spec fn tail_l() -> Lang {
    cat(opt(p_s()), lit(str(">")))
}

/// `S? '>'` is white space, then a last `>`.
pub proof fn lemma_tail_shape(u: Seq<u32>)
    ensures
        tail_l()(u) == (u.len() >= 1 && u[u.len() - 1] == 0x3E && forall|i: int| 0 <= i < u.len() - 1 ==> space()(#[trigger] u[i])),
{
    reveal_strlit(">");
    assert(str(">") =~= seq![0x3Eu32]);
    let n = u.len() as int;
    assert(u.subrange(0, n) =~= u);
    if tail_l()(u) {
        let q = lemma_mid(opt(p_s()), lit(str(">")), u, 0, n);
        assert(u.subrange(q, n) == str(">"));
        assert(q == n - 1);
        assert(u.subrange(q, n)[0] == u[n - 1]);
        if q > 0 {
            pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), u.subrange(0, q));
            assert forall|i: int| 0 <= i < n - 1 implies space()(#[trigger] u[i]) by {
                assert(u.subrange(0, q)[i] == u[i]);
            }
        }
    }
    if u.len() >= 1 && u[u.len() - 1] == 0x3E && forall|i: int| 0 <= i < u.len() - 1 ==> space()(#[trigger] u[i]) {
        let x = u.subrange(0, n - 1);
        if n > 1 {
            pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), x);
            assert forall|i: int| 0 <= i < x.len() implies space()(#[trigger] x[i]) by {
                assert(x[i] == u[i]);
            }
        }
        assert(opt(p_s())(x));
        assert(u.subrange(n - 1, n) =~= str(">"));
    }
}

/// `S? '>'` starts outside the name characters, and with white space or `>`.
pub proof fn lemma_tail_starts()
    ensures
        crate::element::starts_outside(tail_l(), name_char()),
{
    crate::decls::lemma_name_class();
    assert forall|w: Seq<u32>| #[trigger] tail_l()(w) implies w.len() >= 1 && !name_char()(w[0]) by {
        lemma_tail_shape(w);
        if w.len() > 1 {
            assert(space()(w[0]));
        } else {
            assert(!name_char()(0x3Eu32)) by {
                reveal(pruvo_xml_spec::names::p_name_char);
            }
        }
    }
}

/// `cat` is associative, as languages.
pub proof fn lemma_assoc_eq(a: Lang, b: Lang, c: Lang)
    ensures
        cat(cat(a, b), c) == cat(a, cat(b, c)),
{
    assert forall|s: Seq<u32>| #[trigger] cat(cat(a, b), c)(s) == cat(a, cat(b, c))(s) by {
        pruvo_xml_spec::interp::grammar::lemma_cat_assoc(a, b, c, s);
    }
    assert(cat(cat(a, b), c) =~= cat(a, cat(b, c)));
}

/// An optional part then a tail: the tail alone, or the part then the tail.
pub proof fn lemma_opt_cat(x: Lang, tl: Lang, u: Seq<u32>)
    ensures
        cat(opt(x), tl)(u) == (tl(u) || cat(x, tl)(u)),
{
    let n = u.len() as int;
    assert(u.subrange(0, n) =~= u);
    if cat(opt(x), tl)(u) {
        let q = lemma_mid(opt(x), tl, u, 0, n);
        if q == 0 {
            assert(u.subrange(0, n) =~= u.subrange(q, n));
        }
    }
    if tl(u) {
        assert(u.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(opt(x)(u.subrange(0, 0)));
        assert(u.subrange(0, n) =~= u);
    }
    if cat(x, tl)(u) {
        let q = lemma_mid(x, tl, u, 0, n);
        assert(opt(x)(u.subrange(0, q)));
    }
}

/// An [75] `ExternalID` starts with `S` or `P`.
pub proof fn lemma_ext_first(w: Seq<u32>)
    requires
        p_external_id()(w),
    ensures
        w.len() >= 1 && (w[0] == 0x53 || w[0] == 0x50),
{
    reveal_strlit("SYSTEM");
    reveal_strlit("PUBLIC");
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    if cat(lit(str("SYSTEM")), cat(p_s(), pruvo_xml_spec::common::p_system_literal()))(w) {
        crate::seq::lemma_cat_lit(str("SYSTEM"), cat(p_s(), pruvo_xml_spec::common::p_system_literal()), w, 0, n);
        assert(w.subrange(0, 6)[0] == w[0]);
    } else {
        crate::seq::lemma_cat_lit(
            str("PUBLIC"),
            cat(p_s(), cat(pruvo_xml_spec::common::p_pubid_literal(), cat(p_s(), pruvo_xml_spec::common::p_system_literal()))),
            w,
            0,
            n,
        );
        assert(w.subrange(0, 6)[0] == w[0]);
    }
}

/// `'NDATA' S name S? '>'` from `s1`, with the white space after `NDATA` ending at `s2` and the name
/// characters after it at `n2`.
pub open spec fn nd_after(nl: Lang) -> Lang {
    cat(lit(str("NDATA")), cat(p_s(), cat(nl, tail_l())))
}

/// `S 'NDATA' S name` then the tail is white space, then `nd_after`.
proof fn lemma_nd_forms(nl: Lang)
    ensures
        cat(cat(p_s(), cat(lit(str("NDATA")), cat(p_s(), nl))), tail_l()) == cat(p_s(), nd_after(nl)),
{
    let h = str("NDATA");
    lemma_assoc_eq(p_s(), cat(lit(h), cat(p_s(), nl)), tail_l());
    lemma_assoc_eq(lit(h), cat(p_s(), nl), tail_l());
    lemma_assoc_eq(p_s(), nl, tail_l());
}

/// White space is a run of white space; `nd_after` starts with `N`.
proof fn lemma_nd_runs(nl: Lang)
    ensures
        crate::element::all_in_class(p_s(), space()),
        crate::element::starts_outside(nd_after(nl), space()),
        forall|w: Seq<u32>| #[trigger] nd_after(nl)(w) ==> w.len() >= 1 && w[0] == 0x4E,
{
    reveal_strlit("NDATA");
    let h = str("NDATA");
    assert(h =~= seq![0x4Eu32, 0x44, 0x41, 0x54, 0x41]);
    assert forall|w: Seq<u32>, q: int| p_s()(w) && 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
    }
    assert forall|w: Seq<u32>| #[trigger] nd_after(nl)(w) implies w.len() >= 1 && w[0] == 0x4E by {
        assert(w.subrange(0, w.len() as int) =~= w);
        crate::seq::lemma_cat_lit(h, cat(p_s(), cat(nl, tail_l())), w, 0, w.len() as int);
        assert(w.subrange(0, 5)[0] == w[0]);
    }
}

/// `nd_after` from `s1` to `b`, with the white space after `NDATA` ending at `s2` and the name
/// characters at `n2`: `NDATA`, white space, the name in `nl`, then the tail.
proof fn lemma_nd_after(nl: Lang, t: Seq<u32>, s1: int, s2: int, n2: int, b: int)
    requires
        name_sub(nl),
        0 <= s1 <= b <= t.len(),
        s1 + 5 <= s2 <= n2 <= t.len(),
        longest_run(space(), t, s1 + 5, s2),
        longest_run(name_char(), t, s2, n2),
    ensures
        nd_after(nl)(t.subrange(s1, b)) == (s1 + 5 <= b && t.subrange(s1, s1 + 5) == str("NDATA") && s2 > s1 + 5 && n2 <= b
            && nl(t.subrange(s2, n2)) && tail_l()(t.subrange(n2, b))),
{
    reveal_strlit("NDATA");
    lemma_nd_runs(nl);
    lemma_name_sub_run(nl, tail_l());
    lemma_tail_starts();
    crate::seq::lemma_cat_lit(str("NDATA"), cat(p_s(), cat(nl, tail_l())), t, s1, b);
    if s1 + 5 <= b {
        crate::seq::lemma_cat_run(p_s(), cat(nl, tail_l()), space(), t, s1 + 5, s2, b);
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), t.subrange(s1 + 5, s2));
        assert forall|i: int| 0 <= i < t.subrange(s1 + 5, s2).len() implies space()(#[trigger] t.subrange(s1 + 5, s2)[i]) by {
            assert(t.subrange(s1 + 5, s2)[i] == t[s1 + 5 + i]);
        }
        if s2 <= b {
            crate::seq::lemma_cat_run(nl, tail_l(), name_char(), t, s2, n2, b);
        }
    }
}

/// The part after an `ExternalID`, from `x` to `b`, when the white space after `x` ends at `s1`:
/// the tail alone, or `NDATA`, which starts at `s1` with `N`.
proof fn lemma_nd_split(nl: Lang, t: Seq<u32>, x: int, s1: int, b: int)
    requires
        0 <= x <= b <= t.len(),
        x <= s1 <= t.len(),
        longest_run(space(), t, x, s1),
    ensures
        cat(opt(cat(p_s(), cat(lit(str("NDATA")), cat(p_s(), nl)))), tail_l())(t.subrange(x, b)) == (tail_l()(t.subrange(x, b))
            || (s1 > x && s1 <= b && nd_after(nl)(t.subrange(s1, b)))),
        tail_l()(t.subrange(x, b)) ==> s1 < b && t[s1] == 0x3E,
        s1 <= b && nd_after(nl)(t.subrange(s1, b)) ==> s1 < b && t[s1] == 0x4E,
{
    let u = t.subrange(x, b);
    lemma_opt_cat(cat(p_s(), cat(lit(str("NDATA")), cat(p_s(), nl))), tail_l(), u);
    lemma_nd_forms(nl);
    lemma_nd_runs(nl);
    crate::seq::lemma_cat_run(p_s(), nd_after(nl), space(), t, x, s1, b);
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), t.subrange(x, s1));
    assert forall|i: int| 0 <= i < t.subrange(x, s1).len() implies space()(#[trigger] t.subrange(x, s1)[i]) by {
        assert(t.subrange(x, s1)[i] == t[x + i]);
    }
    if tail_l()(u) {
        lemma_tail_shape(u);
        assert(u[u.len() - 1] == t[b - 1]);
        if s1 >= b {
            assert(space()(t[b - 1]));
        }
        if s1 - x < u.len() - 1 {
            assert(u[s1 - x] == t[s1]);
            assert(space()(u[s1 - x]));
        }
        assert(u[s1 - x] == t[s1]);
    }
    if s1 <= b && nd_after(nl)(t.subrange(s1, b)) {
        assert(t.subrange(s1, b)[0] == t[s1]);
    }
}

/// **The optional `NDATA` name before the end of a general entity's declaration, from `x`, as an
/// [4] `NCName`**: the first character after the white space tells `NDATA` from the end. At most
/// `3 * (b - x) + 4` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn nd_names(t: &[u32], x: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        x <= b <= t@.len(),
        cat(opt(p_ndata_decl()), tail_l())(t@.subrange(x as int, b as int)),
    ensures
        r.0 == cat(opt(ndata_decl_n(ns_p_nc_name())), tail_l())(t@.subrange(x as int, b as int)),
        r.1@ <= 3 * (b - x) + 4,
{
    let (s1, Ghost(c0)) = run_end(t, x, &is_space, Ghost(space()));
    proof {
        lemma_name_subs();
        lemma_nd_split(p_name_grammar(), t@, x as int, s1 as int, b as int);
        lemma_nd_split(ns_p_nc_name(), t@, x as int, s1 as int, b as int);
    }
    if s1 < b && b - s1 >= 5 && t[s1] == 0x4E {
        let (s2, n2, Ghost(c1)) = head_name(t, s1, 5);
        proof {
            lemma_nd_after(p_name_grammar(), t@, s1 as int, s2 as int, n2 as int, b as int);
            lemma_nd_after(ns_p_nc_name(), t@, s1 as int, s2 as int, n2 as int, b as int);
        }
        let (ok, Ghost(c2)) = nc_name_at(t, s2, n2);
        return (ok, Ghost(c0 + c1 + c2 + 1));
    }
    proof {
        if s1 <= b && nd_after(p_name_grammar())(t@.subrange(s1 as int, b as int)) {
            reveal_strlit("NDATA");
            crate::seq::lemma_cat_lit(str("NDATA"), cat(p_s(), cat(p_name_grammar(), tail_l())), t@, s1 as int, b as int);
        }
    }
    (true, Ghost(c0 + 1))
}

/// The entity values of the internal subset start with a quote, and `ExternalID`s with `S` or `P`.
proof fn lemma_def_starts()
    ensures
        forall|w: Seq<u32>| #[trigger] entity_value_without_pe()(w) ==> w.len() >= 1 && (w[0] == 0x22 || w[0] == 0x27),
        forall|w: Seq<u32>| #[trigger] entity_value_n(ns_p_nc_name())(w) ==> w.len() >= 1 && (w[0] == 0x22 || w[0] == 0x27),
{
    lemma_ev_subs();
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    assert forall|w: Seq<u32>| #[trigger] entity_value_without_pe()(w) implies w.len() >= 1 && (w[0] == 0x22 || w[0] == 0x27) by {
        lemma_wrapped(0x22, 0x22, star(alt(class(entity_value_char_dquote()), p_reference())), w);
        lemma_wrapped(0x27, 0x27, star(alt(class(entity_value_char_squote()), p_reference())), w);
    }
}

/// A definition `d` (an alternative of an entity value `a` and something `b` starting with `S` or
/// `P`), from `p` where the white space ended, then the tail: the value when `t[p]` is a quote, `b`
/// otherwise.
proof fn lemma_def_alt(a: Lang, b: Lang, t: Seq<u32>, p: int, e: int)
    requires
        0 <= p <= e <= t.len(),
        forall|w: Seq<u32>| #[trigger] a(w) ==> w.len() >= 1 && (w[0] == 0x22 || w[0] == 0x27),
        forall|w: Seq<u32>| #[trigger] b(w) ==> w.len() >= 1 && (w[0] == 0x53 || w[0] == 0x50),
    ensures
        cat(alt(a, b), tail_l())(t.subrange(p, e)) == if p < e && (t[p] == 0x22 || t[p] == 0x27) {
            cat(a, tail_l())(t.subrange(p, e))
        } else {
            cat(b, tail_l())(t.subrange(p, e))
        },
{
    crate::decls::lemma_cat_alt(a, b, tail_l(), t.subrange(p, e));
    if cat(a, tail_l())(t.subrange(p, e)) {
        let q = lemma_mid(a, tail_l(), t, p, e);
        assert(t.subrange(p, q)[0] == t[p]);
    }
    if cat(b, tail_l())(t.subrange(p, e)) {
        let q = lemma_mid(b, tail_l(), t, p, e);
        assert(t.subrange(p, q)[0] == t[p]);
    }
}

/// White space then a part that starts outside white space, from `n` where the white space ends at
/// `p`.
pub proof fn lemma_s_then(r: Lang, t: Seq<u32>, n: int, p: int, b: int)
    requires
        0 <= n <= b <= t.len(),
        n <= p <= t.len(),
        longest_run(space(), t, n, p),
        crate::element::starts_outside(r, space()),
    ensures
        cat(p_s(), r)(t.subrange(n, b)) == (p > n && p <= b && r(t.subrange(p, b))),
{
    lemma_nd_runs(p_name_grammar());
    crate::seq::lemma_cat_run(p_s(), r, space(), t, n, p, b);
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), t.subrange(n, p));
    assert forall|i: int| 0 <= i < t.subrange(n, p).len() implies space()(#[trigger] t.subrange(n, p)[i]) by {
        assert(t.subrange(n, p)[i] == t[n + i]);
    }
}

/// A definition and the tail start with a quote, `S` or `P`: outside white space.
proof fn lemma_def_tail_starts(d: Lang)
    requires
        forall|w: Seq<u32>| #[trigger] d(w) ==> w.len() >= 1 && (w[0] == 0x22 || w[0] == 0x27 || w[0] == 0x53 || w[0] == 0x50),
    ensures
        crate::element::starts_outside(cat(d, tail_l()), space()),
{
    assert forall|w: Seq<u32>| #[trigger] cat(d, tail_l())(w) implies w.len() >= 1 && !space()(w[0]) by {
        let n = w.len() as int;
        assert(w.subrange(0, n) =~= w);
        let q = lemma_mid(d, tail_l(), w, 0, n);
        assert(w.subrange(0, q)[0] == w[0]);
    }
}

/// **What follows a general entity's name, from `n`, with its value's references and its `NDATA`
/// name [4] `NCName`s**: white space, then the value's names (`ev_names`) or the `NDATA` name after
/// the `ExternalID` (`nd_names`). At most `12 * (b - n) + 30` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn ge_rest_names(t: &[u32], n: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        n <= b <= t@.len(),
        cat(p_s(), cat(entity_def_with(entity_value_without_pe()), tail_l()))(t@.subrange(n as int, b as int)),
    ensures
        r.0 == cat(p_s(), cat(entity_def_n(ns_p_nc_name()), tail_l()))(t@.subrange(n as int, b as int)),
        r.1@ <= 12 * (b - n) + 30,
{
    let ghost evw = entity_value_without_pe();
    let ghost evn = entity_value_n(ns_p_nc_name());
    let ghost ext = cat(p_external_id(), opt(p_ndata_decl()));
    let ghost extn = cat(p_external_id(), opt(ndata_decl_n(ns_p_nc_name())));
    proof {
        lemma_def_starts();
        lemma_ev_subs();
        assert forall|w: Seq<u32>| #[trigger] ext(w) implies w.len() >= 1 && (w[0] == 0x53 || w[0] == 0x50) by {
            assert(w.subrange(0, w.len() as int) =~= w);
            let q = lemma_mid(p_external_id(), opt(p_ndata_decl()), w, 0, w.len() as int);
            lemma_ext_first(w.subrange(0, q));
            assert(w.subrange(0, q)[0] == w[0]);
        }
        assert forall|w: Seq<u32>| #[trigger] extn(w) implies w.len() >= 1 && (w[0] == 0x53 || w[0] == 0x50) by {
            assert(w.subrange(0, w.len() as int) =~= w);
            let q = lemma_mid(p_external_id(), opt(ndata_decl_n(ns_p_nc_name())), w, 0, w.len() as int);
            lemma_ext_first(w.subrange(0, q));
            assert(w.subrange(0, q)[0] == w[0]);
        }
        lemma_def_tail_starts(alt(evw, ext));
        lemma_def_tail_starts(alt(evn, extn));
    }
    let (p, Ghost(c0)) = run_end(t, n, &is_space, Ghost(space()));
    proof {
        lemma_s_then(cat(alt(evw, ext), tail_l()), t@, n as int, p as int, b as int);
        lemma_s_then(cat(alt(evn, extn), tail_l()), t@, n as int, p as int, b as int);
        lemma_def_alt(evw, ext, t@, p as int, b as int);
        lemma_def_alt(evn, extn, t@, p as int, b as int);
    }
    if p < b && (t[p] == 0x22 || t[p] == 0x27) {
        let (eo, Ghost(c1)) = crate::lex::rec_entity_value(t, p);
        let e = match eo {
            Some(e) => e,
            None => {
                proof {
                    let q = lemma_mid(evw, tail_l(), t@, p as int, b as int);
                    assert(p_entity_value()(t@.subrange(p as int, q)));
                }
                return (false, Ghost(0));
            },
        };
        proof {
            lemma_end_split(p_entity_value(), evw, tail_l(), t@, p as int, e, b as int);
            lemma_end_split(p_entity_value(), evn, tail_l(), t@, p as int, e, b as int);
        }
        let (ok, Ghost(c2)) = ev_names(t, p, e);
        proof {
            assert(n <= p && p <= e && e <= b);
            assert(c0 + c1 + c2 + 1 <= 12 * (b - n) + 30) by (nonlinear_arith)
                requires c0 <= 2 * (p - n) + 1, c1 <= 7 * (e - p) + 4, c2 <= 5 * (e - p) + 2, n <= p, p <= e, e <= b;
        }
        return (ok, Ghost(c0 + c1 + c2 + 1));
    }
    let (xo, Ghost(c1)) = crate::decls::rec_external_id(t, p);
    proof {
        lemma_assoc_eq(p_external_id(), opt(p_ndata_decl()), tail_l());
        lemma_assoc_eq(p_external_id(), opt(ndata_decl_n(ns_p_nc_name())), tail_l());
    }
    let x = match xo {
        Some(x) => x,
        None => {
            proof {
                let q = lemma_mid(p_external_id(), cat(opt(p_ndata_decl()), tail_l()), t@, p as int, b as int);
            }
            return (false, Ghost(0));
        },
    };
    proof {
        lemma_end_split(p_external_id(), p_external_id(), cat(opt(p_ndata_decl()), tail_l()), t@, p as int, x, b as int);
        lemma_end_split(p_external_id(), p_external_id(), cat(opt(ndata_decl_n(ns_p_nc_name())), tail_l()), t@, p as int, x, b as int);
    }
    let (ok, Ghost(c2)) = nd_names(t, x, b);
    proof {
        assert(n <= p && p <= x && x <= b);
        assert(c0 + c1 + c2 + 1 <= 12 * (b - n) + 30) by (nonlinear_arith)
            requires c0 <= 2 * (p - n) + 1, c1 <= 5 * (x - p) + 20, c2 <= 3 * (b - x) + 4, n <= p, p <= x, x <= b;
    }
    (ok, Ghost(c0 + c1 + c2 + 1))
}

/// **What follows a parameter entity's name, from `n`, with its value's references [4] `NCName`s**:
/// white space, then the value's names (`ev_names`); an `ExternalID` has none. At most
/// `12 * (b - n) + 30` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn pe_rest_names(t: &[u32], n: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        n <= b <= t@.len(),
        cat(p_s(), cat(pe_def_with(entity_value_without_pe()), tail_l()))(t@.subrange(n as int, b as int)),
    ensures
        r.0 == cat(p_s(), cat(pe_def_n(ns_p_nc_name()), tail_l()))(t@.subrange(n as int, b as int)),
        r.1@ <= 12 * (b - n) + 30,
{
    let ghost evw = entity_value_without_pe();
    let ghost evn = entity_value_n(ns_p_nc_name());
    proof {
        lemma_def_starts();
        lemma_ev_subs();
        assert forall|w: Seq<u32>| #[trigger] p_external_id()(w) implies w.len() >= 1 && (w[0] == 0x53 || w[0] == 0x50) by {
            lemma_ext_first(w);
        }
        lemma_def_tail_starts(alt(evw, p_external_id()));
        lemma_def_tail_starts(alt(evn, p_external_id()));
    }
    let (p, Ghost(c0)) = run_end(t, n, &is_space, Ghost(space()));
    proof {
        lemma_s_then(cat(alt(evw, p_external_id()), tail_l()), t@, n as int, p as int, b as int);
        lemma_s_then(cat(alt(evn, p_external_id()), tail_l()), t@, n as int, p as int, b as int);
        lemma_def_alt(evw, p_external_id(), t@, p as int, b as int);
        lemma_def_alt(evn, p_external_id(), t@, p as int, b as int);
    }
    if p < b && (t[p] == 0x22 || t[p] == 0x27) {
        let (eo, Ghost(c1)) = crate::lex::rec_entity_value(t, p);
        let e = match eo {
            Some(e) => e,
            None => {
                proof {
                    let q = lemma_mid(evw, tail_l(), t@, p as int, b as int);
                    assert(p_entity_value()(t@.subrange(p as int, q)));
                }
                return (false, Ghost(0));
            },
        };
        proof {
            lemma_end_split(p_entity_value(), evw, tail_l(), t@, p as int, e, b as int);
            lemma_end_split(p_entity_value(), evn, tail_l(), t@, p as int, e, b as int);
        }
        let (ok, Ghost(c2)) = ev_names(t, p, e);
        proof {
            assert(n <= p && p <= e && e <= b);
            assert(c0 + c1 + c2 + 1 <= 12 * (b - n) + 30) by (nonlinear_arith)
                requires c0 <= 2 * (p - n) + 1, c1 <= 7 * (e - p) + 4, c2 <= 5 * (e - p) + 2, n <= p, p <= e, e <= b;
        }
        return (ok, Ghost(c0 + c1 + c2 + 1));
    }
    proof {
        assert(cat(p_s(), cat(pe_def_n(ns_p_nc_name()), tail_l())) == cat(p_s(), cat(alt(evn, p_external_id()), tail_l())));
        assert(cat(p_s(), cat(pe_def_with(entity_value_without_pe()), tail_l())) == cat(p_s(), cat(alt(evw, p_external_id()), tail_l())));
    }
    (true, Ghost(c0 + 1))
}

/// White space then anything starts outside the name characters.
pub proof fn lemma_s_first(x: Lang)
    ensures
        crate::element::starts_outside(cat(p_s(), x), name_char()),
{
    crate::decls::lemma_name_class();
    assert forall|w: Seq<u32>| #[trigger] cat(p_s(), x)(w) implies w.len() >= 1 && !name_char()(w[0]) by {
        let n = w.len() as int;
        assert(w.subrange(0, n) =~= w);
        let q = lemma_mid(p_s(), x, w, 0, n);
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w.subrange(0, q));
        assert(w.subrange(0, q)[0] == w[0]);
    }
}

/// **The entity declaration `t[a..b]` with its names [4] `NCName`s** (`entity_decl_n(NCName)`): its
/// own name (`nc_name_at`) and the names in its definition (`ge_rest_names`, `pe_rest_names`). A
/// `%` after `<!ENTITY` and white space makes it a parameter entity's, since no `Name` starts with
/// `%`. At most `14 * (b - a) + 40` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn entity_names(t: &[u32], a: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        entity_decl_with(entity_value_without_pe())(t@.subrange(a as int, b as int)),
    ensures
        r.0 == entity_decl_n(ns_p_nc_name())(t@.subrange(a as int, b as int)),
        r.1@ <= 14 * (b - a) + 40,
{
    let ghost h = str("<!ENTITY");
    let ghost pc = str("%");
    let ghost evw = entity_value_without_pe();
    let ghost rg = cat(p_s(), cat(entity_def_with(evw), tail_l()));
    let ghost rgn = cat(p_s(), cat(entity_def_n(ns_p_nc_name()), tail_l()));
    let ghost rp = cat(p_s(), cat(pe_def_with(evw), tail_l()));
    let ghost rpn = cat(p_s(), cat(pe_def_n(ns_p_nc_name()), tail_l()));
    let ghost xp = cat(lit(pc), cat(p_s(), cat(p_name_grammar(), rp)));
    let ghost xpn = cat(lit(pc), cat(p_s(), cat(ns_p_nc_name(), rpn)));
    proof {
        reveal_strlit("<!ENTITY");
        reveal_strlit("%");
        assert(h.len() == 8);
        assert(pc.len() == 1 && pc[0] == 0x25);
        lemma_name_subs();
        lemma_s_first(cat(entity_def_with(evw), tail_l()));
        lemma_s_first(cat(entity_def_n(ns_p_nc_name()), tail_l()));
        lemma_s_first(cat(pe_def_with(evw), tail_l()));
        lemma_s_first(cat(pe_def_n(ns_p_nc_name()), tail_l()));
        assert(entity_decl_with(evw) == alt(cat(lit(h), cat(p_s(), cat(p_name_grammar(), rg))), cat(lit(h), cat(p_s(), xp))));
        assert(entity_decl_n(ns_p_nc_name()) == alt(cat(lit(h), cat(p_s(), cat(ns_p_nc_name(), rgn))), cat(lit(h), cat(p_s(), xpn))));
        crate::seq::lemma_cat_lit(h, cat(p_s(), xp), t@, a as int, b as int);
        crate::seq::lemma_cat_lit(h, cat(p_s(), xpn), t@, a as int, b as int);
        assert(crate::element::starts_outside(xp, space())) by {
            assert forall|w: Seq<u32>| #[trigger] xp(w) implies w.len() >= 1 && !space()(w[0]) by {
                crate::seq::lemma_cat_lit(pc, cat(p_s(), cat(p_name_grammar(), rp)), w, 0, w.len() as int);
                assert(w.subrange(0, w.len() as int) =~= w);
                assert(w.subrange(0, 1)[0] == w[0]);
            }
        }
        assert(crate::element::starts_outside(xpn, space())) by {
            assert forall|w: Seq<u32>| #[trigger] xpn(w) implies w.len() >= 1 && !space()(w[0]) by {
                crate::seq::lemma_cat_lit(pc, cat(p_s(), cat(ns_p_nc_name(), rpn)), w, 0, w.len() as int);
                assert(w.subrange(0, w.len() as int) =~= w);
                assert(w.subrange(0, 1)[0] == w[0]);
            }
        }
    }
    let (s, n, Ghost(c0)) = head_name(t, a, 8);
    proof {
        lemma_hsn(h, p_name_grammar(), rg, t@, a as int, s as int, n as int, b as int);
        lemma_hsn(h, ns_p_nc_name(), rgn, t@, a as int, s as int, n as int, b as int);
        if s <= b {
            lemma_s_then(xp, t@, (a + 8) as int, s as int, b as int);
            lemma_s_then(xpn, t@, (a + 8) as int, s as int, b as int);
        }
    }
    if s < b && t[s] == 0x25 {
        // A parameter entity's declaration: no name starts at `s`.
        proof {
            crate::decls::lemma_name_class();
            assert(!name_char()(t@[s as int]));
            assert(n == s);
            assert(!p_name_grammar()(t@.subrange(s as int, n as int))) by {
                if p_name_grammar()(t@.subrange(s as int, n as int)) {
                    pruvo_xml_spec::interp::names::lemma_name_grammar(t@.subrange(s as int, n as int));
                }
            }
            crate::seq::lemma_cat_lit(pc, cat(p_s(), cat(p_name_grammar(), rp)), t@, s as int, b as int);
            crate::seq::lemma_cat_lit(pc, cat(p_s(), cat(ns_p_nc_name(), rpn)), t@, s as int, b as int);
            assert(t@.subrange(s as int, s + 1) =~= pc);
        }
        let (s2, n2, Ghost(c1)) = head_name(t, s, 1);
        proof {
            lemma_hsn(pc, p_name_grammar(), rp, t@, s as int, s2 as int, n2 as int, b as int);
            lemma_hsn(pc, ns_p_nc_name(), rpn, t@, s as int, s2 as int, n2 as int, b as int);
        }
        if !(s2 > s + 1 && n2 <= b) {
            return (false, Ghost(c0 + c1 + 1));
        }
        let (ok1, Ghost(c2)) = crate::nsname::nc_name_at(t, s2, n2);
        if !ok1 {
            return (false, Ghost(c0 + c1 + c2 + 1));
        }
        let (ok2, Ghost(c3)) = pe_rest_names(t, n2, b);
        proof {
            assert(c0 + c1 + c2 + c3 + 1 <= 14 * (b - a) + 40) by (nonlinear_arith)
                requires c0 <= 2 * (n - a) + 2, c1 <= 2 * (n2 - s) + 2, c2 <= n2 - s2 + 1,
                    c3 <= 12 * (b - n2) + 30, a <= n, n == s, s < s2, s2 <= n2, n2 <= b;
        }
        return (ok2, Ghost(c0 + c1 + c2 + c3 + 1));
    }
    // A general entity's declaration.
    proof {
        if s < b {
            crate::seq::lemma_cat_lit(pc, cat(p_s(), cat(p_name_grammar(), rp)), t@, s as int, b as int);
            crate::seq::lemma_cat_lit(pc, cat(p_s(), cat(ns_p_nc_name(), rpn)), t@, s as int, b as int);
        }
    }
    if !(s > a + 8 && n <= b) {
        return (false, Ghost(c0 + 1));
    }
    let (ok1, Ghost(c1)) = crate::nsname::nc_name_at(t, s, n);
    if !ok1 {
        return (false, Ghost(c0 + c1 + 1));
    }
    let (ok2, Ghost(c2)) = ge_rest_names(t, n, b);
    proof {
        assert(c0 + c1 + c2 + 1 <= 14 * (b - a) + 40) by (nonlinear_arith)
            requires c0 <= 2 * (n - a) + 2, c1 <= n - s + 1, c2 <= 12 * (b - n) + 30, a <= s, s <= n, n <= b;
    }
    (ok2, Ghost(c0 + c1 + c2 + 1))
}

// --- Lists of names: `(S? '|' S? name)*` ---------------------------------------------------------------

/// `S? '|' S? nl`, the repeated part of [51] (`mixed_more_n`) and of [58] (`notation_type_more_n`).
pub open spec fn bar_l(nl: Lang) -> Lang {
    cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), nl)))
}

/// What may end a list: its strings start with neither white space, `|` nor a name character.
pub open spec fn list_end(z2: Lang) -> bool {
    forall|w: Seq<u32>| #[trigger] z2(w) ==> w.len() >= 1 && !space()(w[0]) && w[0] != 0x7C && !name_char()(w[0])
}

/// `S? z2` starts outside `c` when `z2` does and `c` holds of no white space.
pub proof fn lemma_opt_s_starts(z2: Lang, c: spec_fn(u32) -> bool)
    requires
        crate::element::starts_outside(z2, c),
        forall|x: u32| #[trigger] space()(x) ==> !c(x),
    ensures
        crate::element::starts_outside(cat(opt(p_s()), z2), c),
{
    crate::seq::lemma_cat_opt_eq(p_s(), z2);
    assert forall|w: Seq<u32>| #[trigger] p_s()(w) implies w.len() >= 1 && !c(w[0]) by {
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
    }
    crate::seq::lemma_starts_cat(p_s(), z2, c);
}

/// One step of a list from `k`, with the white space ending at `a`: a `|` at `a` reads a name
/// from `b2` (after the white space following it) to `n2`, the end of the name characters; anything
/// else ends the list.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_bar_list_at(nl: Lang, z2: Lang, t: Seq<u32>, k: int, a: int, b2: int, n2: int, e: int)
    requires
        name_sub(nl),
        list_end(z2),
        crate::decls::ws_to(t, k, a),
        k <= e <= t.len(),
        a < t.len() && t[a] == 0x7C ==> crate::decls::ws_to(t, a + 1, b2) && longest_run(name_char(), t, b2, n2),
    ensures
        !(a < t.len() && t[a] == 0x7C) ==> crate::seq::star_then(bar_l(nl), cat(opt(p_s()), z2))(t.subrange(k, e))
            == cat(opt(p_s()), z2)(t.subrange(k, e)),
        a < t.len() && t[a] == 0x7C ==> crate::seq::star_then(bar_l(nl), cat(opt(p_s()), z2))(t.subrange(k, e)) == (
        n2 <= e && nl(t.subrange(b2, n2)) && crate::seq::star_then(bar_l(nl), cat(opt(p_s()), z2))(t.subrange(n2, e))),
{
    let z = cat(opt(p_s()), z2);
    let r = crate::seq::star_then(bar_l(nl), z);
    reveal_strlit("|");
    assert(str("|") =~= seq![0x7Cu32]);
    crate::decls::lemma_s_class();
    crate::decls::lemma_name_class();
    crate::elemdecl::lemma_star_then_unfold(bar_l(nl), z);
    assert(crate::element::starts_outside(z2, space()));
    // `z` reads `z2` at `a`, which does not start with `|`.
    crate::seq::lemma_cat_run(opt(p_s()), z2, space(), t, k, a, e);
    if a < e && t[a] == 0x7C && z2(t.subrange(a, e)) {
        assert(t.subrange(a, e)[0] == t[a]);
    }
    // `bar r` reads `|` at `a`.
    crate::seq::lemma_assoc(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), nl)), r);
    crate::seq::lemma_assoc(lit(str("|")), cat(opt(p_s()), nl), r);
    crate::seq::lemma_assoc(opt(p_s()), nl, r);
    crate::elemdecl::lemma_sep_at(str("|"), cat(opt(p_s()), cat(nl, r)), t, k, a, e);
    if a < t.len() && t[a] == 0x7C {
        lemma_name_sub_run(nl, r);
        crate::decls::lemma_s_span(t, a + 1, b2);
        if a + 1 <= e {
            crate::seq::lemma_cat_run(opt(p_s()), cat(nl, r), space(), t, a + 1, b2, e);
        }
        // The rest starts outside the name characters.
        crate::seq::lemma_opt_s_lit_starts(str("|"), cat(opt(p_s()), nl), name_char());
        assert(crate::element::starts_outside(z2, name_char()));
        lemma_opt_s_starts(z2, name_char());
        crate::seq::lemma_star_then_starts(bar_l(nl), z, name_char());
        if b2 <= e {
            crate::seq::lemma_cat_run(nl, r, name_char(), t, b2, n2, e);
        }
    }
}

/// **The names of a list, from `k`**: given `(S? '|' S? Name)* S? z2` on `t[k..e]`, whether every
/// name is among those of mode `m` (`nl_of`). At most `6 * (e - k) + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
// `e` is read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn bar_list(t: &[u32], k: usize, e: usize, m: u8, Ghost(z2): Ghost<spec_fn(Seq<u32>) -> bool>) -> (r: (bool, Ghost<nat>))
    requires
        k <= e <= t@.len(),
        list_end(z2),
        crate::seq::star_then(bar_l(p_name_grammar()), cat(opt(p_s()), z2))(t@.subrange(k as int, e as int)),
    ensures
        r.0 == crate::seq::star_then(bar_l(nl_of(m)), cat(opt(p_s()), z2))(t@.subrange(k as int, e as int)),
        r.1@ <= 6 * (e - k) + 1,
{
    let ghost z = cat(opt(p_s()), z2);
    let ghost q = nl_of(m);
    let ghost rn = crate::seq::star_then(bar_l(p_name_grammar()), z);
    let ghost rq = crate::seq::star_then(bar_l(q), z);
    proof {
        lemma_nl_of(m);
        lemma_name_subs();
    }
    let mut ok = true;
    let mut pos = k;
    let ghost mut cost: nat = 0;
    loop
        invariant
            k <= pos <= e <= t@.len(),
            list_end(z2),
            name_sub(q),
            name_sub(p_name_grammar()),
            q == nl_of(m),
            z == cat(opt(p_s()), z2),
            rn == crate::seq::star_then(bar_l(p_name_grammar()), z),
            rq == crate::seq::star_then(bar_l(q), z),
            rn(t@.subrange(pos as int, e as int)),
            rq(t@.subrange(k as int, e as int)) == (ok && rq(t@.subrange(pos as int, e as int))),
            cost <= 6 * (pos - k),
        decreases e - pos,
    {
        let (a, Ghost(c0)) = run_end(t, pos, &is_space, Ghost(space()));
        if !(a < t.len() && t[a] == 0x7C) {
            proof {
                lemma_bar_list_at(p_name_grammar(), z2, t@, pos as int, a as int, 0, 0, e as int);
                lemma_bar_list_at(q, z2, t@, pos as int, a as int, 0, 0, e as int);
                // The end `z2` is not empty, so the white space stops before `e`.
                crate::decls::lemma_s_class();
                crate::seq::lemma_cat_run(opt(p_s()), z2, space(), t@, pos as int, a as int, e as int);
                assert(a < e);
            }
            return (ok, Ghost(cost + c0 + 1));
        }
        let (b2, Ghost(c1)) = run_end(t, a + 1, &is_space, Ghost(space()));
        let (n2, Ghost(c2)) = run_end(t, b2, &is_name_char, Ghost(name_char()));
        proof {
            lemma_bar_list_at(p_name_grammar(), z2, t@, pos as int, a as int, b2 as int, n2 as int, e as int);
            lemma_bar_list_at(q, z2, t@, pos as int, a as int, b2 as int, n2 as int, e as int);
        }
        let (okn, Ghost(c3)) = name_in(t, b2, n2, m);
        ok = ok && okn;
        proof {
            cost = cost + c0 + c1 + c2 + c3 + 1;
        }
        pos = n2;
    }
}

} // verus!
