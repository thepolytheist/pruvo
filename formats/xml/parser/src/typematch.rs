//! WFC Element Type Match over the skeleton (decision 0018, step 4): a walk over the document
//! element's events with a stack of the open start tags' names, proven equal to
//! `element::wfc_element_type_match` on the element.
//!
//! The walk's invariant has the shape of `rec_element`'s: from the event at `k`, inside the open
//! elements named `ns`, the element from `i` matches the constraint and ends at `e` exactly when
//! `remm(ns)` spans `t[k..e]`, where `remm(ns)` is what is left: the rest of the innermost
//! content, an end tag with the innermost name, and so on out.

use crate::element::Event;
use crate::element::Kind;
#[cfg(verus_only)]
use crate::element::{
    all_in_class, content_of, event_ok, kind_lang, lemma_content_cd, lemma_content_facts,
    lemma_content_item, lemma_content_x, lemma_element_like, starts_outside, tiles,
};
#[cfg(verus_only)]
use crate::lex::longest_run;
#[cfg(verus_only)]
use crate::seq::{lemma_cat_at, lemma_cat_sub, sub_lang};
use crate::skeleton::Body;
#[cfg(verus_only)]
use crate::skeleton::body_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::element::*;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::{item_with, lemma_item_starts};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::element::lemma_element_match_fixpoint;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::{lemma_cat_assoc, lemma_cat_lit_left, lemma_plus_class};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, name_start_char, p_name_grammar};
use vstd::prelude::*;

verus! {

// --- The constraint's elements are elements -------------------------------------------------------

/// WFC Element Type Match on [39].
pub open spec fn etm() -> Lang {
    wfc_element_type_match()
}

/// [43] `content` with its elements in `etm`.
pub open spec fn cm() -> Lang {
    content_with(etm())
}

/// A literal name is a name.
proof fn lemma_lit_name(n: Seq<u32>)
    requires
        p_name_grammar()(n),
    ensures
        sub_lang(lit(n), p_name_grammar()),
{
}

/// A start tag or end tag with a given name is one.
proof fn lemma_named_sub(n: Seq<u32>)
    requires
        p_name_grammar()(n),
    ensures
        sub_lang(stag_named(n), p_stag()),
        sub_lang(etag_named(n), p_etag()),
{
    lemma_lit_name(n);
    let rest = cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))));
    let erest = cat(opt(p_s()), lit(str(">")));
    assert(sub_lang(rest, rest));
    assert(sub_lang(erest, erest));
    assert(sub_lang(lit(str("<")), lit(str("<"))));
    assert(sub_lang(lit(str("</")), lit(str("</"))));
    lemma_cat_sub(lit(n), p_name_grammar(), rest, rest);
    lemma_cat_sub(lit(str("<")), lit(str("<")), cat(lit(n), rest), cat(p_name_grammar(), rest));
    lemma_cat_sub(lit(n), p_name_grammar(), erest, erest);
    lemma_cat_sub(lit(str("</")), lit(str("</")), cat(lit(n), erest), cat(p_name_grammar(), erest));
}

/// The constraint's elements nested `d` deep are elements nested `d` deep.
proof fn lemma_etm_at_sub(d: nat)
    ensures
        sub_lang(element_match_at(d), element_at(d)),
    decreases d,
{
    if d > 0 {
        let e1 = element_match_at((d - 1) as nat);
        let e2 = element_at((d - 1) as nat);
        lemma_etm_at_sub((d - 1) as nat);
        crate::seq::lemma_content_with_sub(e1, e2);
        assert forall|w: Seq<u32>| #[trigger] element_match_at(d)(w) implies element_at(d)(w) by {
            assert(element_match_with(e1)(w));
            if !p_empty_elem_tag()(w) {
                let n = choose|n: Seq<u32>|
                    p_name_grammar()(n) && #[trigger] cat(stag_named(n), cat(content_with(e1), etag_named(n)))(w);
                lemma_named_sub(n);
                lemma_cat_sub(content_with(e1), content_with(e2), etag_named(n), p_etag());
                lemma_cat_sub(stag_named(n), p_stag(), cat(content_with(e1), etag_named(n)), cat(content_with(e2), p_etag()));
                assert(element_with(e2)(w));
            }
        }
    }
}

/// The constraint's elements are [39] elements.
pub proof fn lemma_etm_sub()
    ensures
        sub_lang(etm(), p_element()),
{
    assert forall|w: Seq<u32>| #[trigger] etm()(w) implies p_element()(w) by {
        let d = choose|d: nat| #[trigger] element_match_at(d)(w);
        lemma_etm_at_sub(d);
        assert(element_at(d)(w));
    }
}

// --- Names in tags ---------------------------------------------------------------------------------

/// What follows the name in a start tag, an empty-element tag or an end tag starts with white
/// space, `>` or `/`, none of them a name character.
pub proof fn lemma_after_name(x: Seq<u32>, cl: Seq<u32>)
    requires
        cl.len() >= 1,
        !name_char()(cl[0]),
        cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(cl)))(x) || cat(opt(p_s()), lit(cl))(x),
    ensures
        x.len() >= 1,
        !name_char()(x[0]),
{
    crate::decls::lemma_name_class();
    let n = x.len() as int;
    assert(x.subrange(0, n) =~= x);
    let sa = cat(p_s(), p_attribute());
    let tl = cat(opt(p_s()), lit(cl));
    let mut a = 0;
    if !tl(x) {
        a = lemma_mid(star(sa), tl, x, 0, n);
        if a > 0 {
            let u = x.subrange(0, a);
            let p1 = choose|p1: int| 1 <= p1 <= u.len() && #[trigger] sa(u.subrange(0, p1)) && in_star(sa, u.subrange(p1, u.len() as int));
            let q = lemma_mid(p_s(), p_attribute(), u, 0, p1);
            lemma_plus_class(space(), u.subrange(0, q));
            assert(u.subrange(0, q)[0] == x[0]);
            return;
        }
        assert(x.subrange(0, n) =~= x.subrange(a, n));
    }
    let g = lemma_mid(opt(p_s()), lit(cl), x, 0, n);
    if g > 0 {
        lemma_plus_class(space(), x.subrange(0, g));
        assert(x.subrange(0, g)[0] == x[0]);
    } else {
        assert(x.subrange(g, n)[0] == x[0]);
    }
}

/// A name `n2` that starts at `a`, followed by something that starts outside the name characters,
/// is the run of name characters from `a` to `ne`.
pub proof fn lemma_name_is_run(t: Seq<u32>, a: int, ne: int, n2: Seq<u32>, q: int)
    requires
        0 <= a < ne <= q <= t.len(),
        longest_run(name_char(), t, a + 1, ne),
        p_name_grammar()(n2),
        a + n2.len() < q,
        t.subrange(a, a + n2.len()) == n2,
        !name_char()(t[a + n2.len()]),
    ensures
        n2 == t.subrange(a, ne),
{
    lemma_name_grammar(n2);
    let l = n2.len() as int;
    if a + l < ne {
        assert(name_char()(t[a + l]));
    }
    if a + l > ne {
        assert(t.subrange(a, a + l)[ne - a] == t[ne]);
        assert(name_char()(n2[ne - a]));
    }
}

/// The name of a start tag found from `k` to `j` is `t[k + 1..ne]`: the tag is that name's
/// `stag_named`, and of no other name.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_stag_name(t: Seq<u32>, k: int, j: int, ne: int)
    requires
        0 <= k < j <= t.len(),
        p_stag()(t.subrange(k, j)),
        k + 1 < ne <= j,
        p_name_grammar()(t.subrange(k + 1, ne)),
        longest_run(name_char(), t, k + 2, ne),
    ensures
        stag_named(t.subrange(k + 1, ne))(t.subrange(k, j)),
        forall|n2: Seq<u32>, q: int|
            #![trigger stag_named(n2)(t.subrange(k, q))]
            k <= q <= t.len() && p_name_grammar()(n2) && stag_named(n2)(t.subrange(k, q)) ==> n2 == t.subrange(k + 1, ne),
{
    reveal_strlit("<");
    reveal_strlit(">");
    assert(str("<") =~= seq![0x3Cu32]);
    assert(str(">") =~= seq![0x3Eu32]);
    crate::decls::lemma_name_class();
    let rest = cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))));
    let n = t.subrange(k + 1, ne);
    // The tag is `<`, its name and the rest; the name ends where the run does.
    crate::seq::lemma_cat_lit(str("<"), cat(p_name_grammar(), rest), t, k, j);
    let q0 = lemma_mid(p_name_grammar(), rest, t, k + 1, j);
    lemma_after_name(t.subrange(q0, j), str(">"));
    assert(t.subrange(q0, j)[0] == t[q0]);
    lemma_name_is_run(t, k + 1, ne, t.subrange(k + 1, q0), j);
    assert(t.subrange(k + 1, q0) =~= t.subrange(k + 1, k + 1 + (q0 - k - 1)));
    assert(lit(n)(t.subrange(k + 1, q0)));
    lemma_cat_at(lit(n), rest, t, k + 1, q0, j);
    lemma_cat_at(lit(str("<")), cat(lit(n), rest), t, k, k + 1, j);
    assert forall|n2: Seq<u32>, q: int|
        #![trigger stag_named(n2)(t.subrange(k, q))]
        k <= q <= t.len() && p_name_grammar()(n2) && stag_named(n2)(t.subrange(k, q)) implies n2 == n by {
        crate::seq::lemma_cat_lit(str("<"), cat(lit(n2), rest), t, k, q);
        crate::seq::lemma_cat_lit(n2, rest, t, k + 1, q);
        lemma_after_name(t.subrange(k + 1 + n2.len(), q), str(">"));
        assert(t.subrange(k + 1 + n2.len(), q)[0] == t[k + 1 + n2.len()]);
        lemma_name_grammar(n2);
        lemma_name_is_run(t, k + 1, ne, n2, q);
    }
}

/// The end tags with the name `n2` from `k` are the end tag found from `k` to `p`, when its name
/// `t[k + 2..ne]` is `n2`, and nothing else.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_etag_named(t: Seq<u32>, k: int, p: int, ne: int, n2: Seq<u32>)
    requires
        0 <= k < p <= t.len(),
        p_etag()(t.subrange(k, p)),
        forall|x: int| k <= x <= t.len() && #[trigger] p_etag()(t.subrange(k, x)) ==> x == p,
        k + 2 < ne <= p,
        p_name_grammar()(t.subrange(k + 2, ne)),
        longest_run(name_char(), t, k + 3, ne),
        p_name_grammar()(n2),
    ensures
        forall|q: int| k <= q <= t.len() ==> #[trigger] etag_named(n2)(t.subrange(k, q)) == (q == p && n2 == t.subrange(k + 2, ne)),
{
    reveal_strlit("</");
    reveal_strlit(">");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert(str(">") =~= seq![0x3Eu32]);
    crate::decls::lemma_name_class();
    lemma_named_sub(n2);
    let rest = cat(opt(p_s()), lit(str(">")));
    let n = t.subrange(k + 2, ne);
    assert forall|q: int| k <= q <= t.len() implies #[trigger] etag_named(n2)(t.subrange(k, q)) == (q == p && n2 == n) by {
        if etag_named(n2)(t.subrange(k, q)) {
            assert(p_etag()(t.subrange(k, q)));
            crate::seq::lemma_cat_lit(str("</"), cat(lit(n2), rest), t, k, q);
            crate::seq::lemma_cat_lit(n2, rest, t, k + 2, q);
            lemma_after_name(t.subrange(k + 2 + n2.len(), q), str(">"));
            assert(t.subrange(k + 2 + n2.len(), q)[0] == t[k + 2 + n2.len()]);
            lemma_name_is_run(t, k + 2, ne, n2, q);
        }
        if q == p && n2 == n {
            crate::seq::lemma_cat_lit(str("</"), cat(p_name_grammar(), rest), t, k, p);
            let q0 = lemma_mid(p_name_grammar(), rest, t, k + 2, p);
            lemma_after_name(t.subrange(q0, p), str(">"));
            assert(t.subrange(q0, p)[0] == t[q0]);
            lemma_name_is_run(t, k + 2, ne, t.subrange(k + 2, q0), p);
            assert(t.subrange(k + 2, q0) =~= t.subrange(k + 2, k + 2 + (q0 - k - 2)));
            assert(lit(n2)(t.subrange(k + 2, q0)));
            lemma_cat_at(lit(n2), rest, t, k + 2, q0, p);
            lemma_cat_at(lit(str("</")), cat(lit(n2), rest), t, k, k + 2, p);
        }
    }
}

// --- What is left inside open elements --------------------------------------------------------------

/// Inside the open elements named `ns` (outermost first), what is left of the outermost element:
/// the rest of the innermost content, its end tag with the innermost name, and so on out. Nothing
/// is left outside all of them.
pub open spec fn remm(ns: Seq<Seq<u32>>) -> Lang
    decreases ns.len(),
{
    if ns.len() == 0 {
        |s: Seq<u32>| s.len() == 0
    } else {
        cat(cm(), xm(ns))
    }
}

/// After the innermost content: its end tag, then what is left further out.
pub open spec fn xm(ns: Seq<Seq<u32>>) -> Lang
    decreases ns.len(), 0nat,
{
    if ns.len() == 0 {
        |s: Seq<u32>| false
    } else {
        cat(etag_named(ns.last()), remm(ns.drop_last()))
    }
}

/// The facts the steps share: content is `content_of` character data and items, character data is
/// a run of `[^<&]`, items start outside it, and what follows content starts with `</`.
pub proof fn lemma_m_facts(ns: Seq<Seq<u32>>)
    requires
        ns.len() > 0,
    ensures
        cm() == content_of(p_char_data(), item_with(etm())),
        remm(ns) == cat(content_of(p_char_data(), item_with(etm())), xm(ns)),
        all_in_class(p_char_data(), not_lt_amp()),
        starts_outside(item_with(etm()), not_lt_amp()),
        starts_outside(xm(ns), not_lt_amp()),
        forall|w: Seq<u32>| #[trigger] xm(ns)(w) ==> w.len() >= 2 && w[0] == 0x3C && w[1] == 0x2F,
        forall|w: Seq<u32>| #[trigger] etm()(w) ==> w.len() >= 2 && w[0] == 0x3C && name_start_char()(w[1]),
{
    lemma_content_facts();
    lemma_element_like();
    lemma_etm_sub();
    reveal_strlit("</");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert forall|w: Seq<u32>| #[trigger] xm(ns)(w) implies w.len() >= 2 && w[0] == 0x3C && w[1] == 0x2F by {
        let n = w.len() as int;
        assert(w.subrange(0, n) =~= w);
        let q = lemma_mid(etag_named(ns.last()), remm(ns.drop_last()), w, 0, n);
        crate::seq::lemma_cat_lit(str("</"), cat(lit(ns.last()), cat(opt(p_s()), lit(str(">")))), w, 0, q);
        assert(w.subrange(0, 2)[0] == w[0] && w.subrange(0, 2)[1] == w[1]);
    }
    assert forall|w: Seq<u32>| #[trigger] item_with(etm())(w) implies w.len() >= 1 && !not_lt_amp()(w[0]) by {
        lemma_item_starts(w);
        if etm()(w) {
            assert(p_element()(w));
        }
    }
}

/// Nothing is left inside an open element in the empty string.
pub proof fn lemma_remm_empty(ns: Seq<Seq<u32>>, w: Seq<u32>)
    requires
        w.len() == 0,
    ensures
        remm(ns)(w) == (ns.len() == 0),
{
    if ns.len() > 0 && remm(ns)(w) {
        lemma_m_facts(ns);
        let q = lemma_mid(cm(), xm(ns), w, 0, 0);
        assert(w.subrange(0, 0) =~= w.subrange(q, 0));
    }
}

/// One more open element, named `n`.
pub proof fn lemma_remm_push(ns: Seq<Seq<u32>>, n: Seq<u32>)
    ensures
        remm(ns.push(n)) == cat(cm(), cat(etag_named(n), remm(ns))),
{
    assert(ns.push(n).drop_last() =~= ns);
    assert(ns.push(n).last() == n);
}

/// From `k`, inside `ns`, what is left is read up to `k2`, inside `ns2`.
pub open spec fn m_step(t: Seq<u32>, k: int, ns: Seq<Seq<u32>>, k2: int, ns2: Seq<Seq<u32>>) -> bool {
    forall|e: int| k <= e <= t.len() ==> #[trigger] remm(ns)(t.subrange(k, e)) == (k2 <= e && remm(ns2)(t.subrange(k2, e)))
}

/// Nothing that is left inside `ns` starts at `k`.
pub open spec fn m_none(t: Seq<u32>, k: int, ns: Seq<Seq<u32>>) -> bool {
    forall|e: int| k <= e <= t.len() ==> !#[trigger] remm(ns)(t.subrange(k, e))
}

/// Character data from `k` to the end `m` of the run of `[^<&]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_m_cd(t: Seq<u32>, k: int, m: int, ns: Seq<Seq<u32>>)
    requires
        ns.len() > 0,
        0 <= k < m <= t.len(),
        longest_run(not_lt_amp(), t, k, m),
        p_char_data()(t.subrange(k, m)),
    ensures
        m_step(t, k, ns, m, ns),
{
    lemma_m_facts(ns);
    let cd = p_char_data();
    let it = item_with(etm());
    let x = xm(ns);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remm(ns)(t.subrange(k, e)) == (m <= e && remm(ns)(t.subrange(m, e))) by {
        let z = t.subrange(k, e);
        if e < m {
            if remm(ns)(z) {
                assert(z.subrange(0, z.len() as int) =~= z);
                let q = lemma_mid(content_of(cd, it), x, z, 0, z.len() as int);
                assert(x(z.subrange(q, z.len() as int)));
                assert(z.subrange(q, z.len() as int)[0] == t[k + q]);
            }
        } else {
            assert forall|q: int| 0 <= q < m - k implies not_lt_amp()(#[trigger] z[q]) by {
                assert(z[q] == t[k + q]);
            }
            if m - k < z.len() {
                assert(z[m - k] == t[m]);
            }
            lemma_content_cd(cd, it, x, not_lt_amp(), z, m - k);
            assert(z.subrange(0, m - k) =~= t.subrange(k, m));
            assert(z.subrange(m - k, z.len() as int) =~= t.subrange(m, e));
        }
    }
}

/// An item from `k` that only `l` among the items matches there, ending only at `p`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_m_item(t: Seq<u32>, k: int, p: int, ns: Seq<Seq<u32>>, l: Lang)
    requires
        ns.len() > 0,
        0 <= k < p <= t.len(),
        k + 1 < t.len(),
        !not_lt_amp()(t[k]),
        t[k] == 0x3C ==> t[k + 1] != 0x2F,
        forall|x: int| k <= x <= t.len() ==> #[trigger] item_with(etm())(t.subrange(k, x)) == (x == p),
        l(t.subrange(k, p)),
    ensures
        m_step(t, k, ns, p, ns),
{
    lemma_m_facts(ns);
    let cd = p_char_data();
    let it = item_with(etm());
    let x = xm(ns);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remm(ns)(t.subrange(k, e)) == (p <= e && remm(ns)(t.subrange(p, e))) by {
        let z = t.subrange(k, e);
        if e == k {
            lemma_remm_empty(ns, z);
        } else {
            assert(z[0] == t[k]);
            lemma_content_item(cd, it, x, not_lt_amp(), z);
            if x(z) {
                assert(z[1] == t[k + 1]);
            }
            assert forall|p2: int| 1 <= p2 <= z.len() implies #[trigger] it(z.subrange(0, p2)) == (k + p2 == p) by {
                assert(z.subrange(0, p2) =~= t.subrange(k, k + p2));
            }
            if p <= e && remm(ns)(t.subrange(p, e)) {
                let p2 = p - k;
                assert(z.subrange(p2, z.len() as int) =~= t.subrange(p, e));
                assert(it(z.subrange(0, p2)));
            }
            if remm(ns)(z) && !x(z) {
                let p2 = choose|p2: int| 1 <= p2 <= z.len() && #[trigger] it(z.subrange(0, p2)) && cat(content_of(cd, it), x)(z.subrange(p2, z.len() as int));
                assert(z.subrange(p2, z.len() as int) =~= t.subrange(k + p2, e));
            }
        }
    }
}

/// An end tag from `k` to `p` named `t[k + 2..ne]`, inside `ns`: when the innermost name is that
/// name, what is left goes on from `p` one element further out; otherwise nothing is left.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_m_etag(t: Seq<u32>, k: int, p: int, ne: int, ns: Seq<Seq<u32>>)
    requires
        ns.len() > 0,
        p_name_grammar()(ns.last()),
        0 <= k < p <= t.len(),
        p_etag()(t.subrange(k, p)),
        forall|x: int| k <= x <= t.len() && #[trigger] p_etag()(t.subrange(k, x)) ==> x == p,
        k + 2 < ne <= p,
        p_name_grammar()(t.subrange(k + 2, ne)),
        longest_run(name_char(), t, k + 3, ne),
    ensures
        ns.last() == t.subrange(k + 2, ne) ==> m_step(t, k, ns, p, ns.drop_last()),
        ns.last() != t.subrange(k + 2, ne) ==> m_none(t, k, ns),
{
    lemma_m_facts(ns);
    lemma_etag_named(t, k, p, ne, ns.last());
    crate::element::lemma_etag_starts(t.subrange(k, p));
    assert(t.subrange(k, p)[0] == t[k] && t.subrange(k, p)[1] == t[k + 1]);
    let cd = p_char_data();
    let it = item_with(etm());
    let x = xm(ns);
    let et = etag_named(ns.last());
    let r = remm(ns.drop_last());
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remm(ns)(t.subrange(k, e)) == (ns.last() == t.subrange(
        k + 2,
        ne,
    ) && p <= e && r(t.subrange(p, e))) by {
        let z = t.subrange(k, e);
        if e == k {
            lemma_remm_empty(ns, z);
        } else {
            assert(z[0] == t[k]);
            assert forall|p2: int| 1 <= p2 <= z.len() implies !#[trigger] it(z.subrange(0, p2)) by {
                let w = z.subrange(0, p2);
                lemma_item_starts(w);
                if it(w) {
                    assert(w[0] == t[k]);
                    if w.len() >= 2 {
                        assert(w[1] == t[k + 1]);
                    }
                }
            }
            lemma_content_x(cd, it, x, not_lt_amp(), z);
            if x(z) {
                assert(z.subrange(0, z.len() as int) =~= z);
                let q = lemma_mid(et, r, t, k, e);
            }
            if ns.last() == t.subrange(k + 2, ne) && p <= e && r(t.subrange(p, e)) {
                lemma_cat_at(et, r, t, k, p, e);
            }
        }
    }
}

/// The facts about a tag found from `k` to `j` (an empty-element tag when `empty`) that the walk
/// reads off its event.
pub open spec fn tag_at(t: Seq<u32>, k: int, j: int, ne: int, empty: bool) -> bool {
    &&& 0 <= k < j <= t.len()
    &&& empty ==> p_empty_elem_tag()(t.subrange(k, j))
    &&& empty ==> forall|x: int| k <= x <= t.len() && #[trigger] p_empty_elem_tag()(t.subrange(k, x)) ==> x == j
    &&& empty ==> forall|x: int| k <= x <= t.len() ==> !#[trigger] p_stag()(t.subrange(k, x))
    &&& !empty ==> p_stag()(t.subrange(k, j))
    &&& !empty ==> forall|x: int| k <= x <= t.len() && #[trigger] p_stag()(t.subrange(k, x)) ==> x == j
    &&& !empty ==> forall|x: int| k <= x <= t.len() ==> !#[trigger] p_empty_elem_tag()(t.subrange(k, x))
    &&& k + 1 < ne <= j
    &&& p_name_grammar()(t.subrange(k + 1, ne))
    &&& longest_run(name_char(), t, k + 2, ne)
}

/// An element of the constraint from `k`, where a tag was found: an empty-element tag is the whole
/// element; after a start tag come content and an end tag with its name.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_etm_tag(t: Seq<u32>, k: int, j: int, ne: int, empty: bool)
    requires
        tag_at(t, k, j, ne, empty),
    ensures
        forall|e: int| k <= e <= t.len() ==> #[trigger] etm()(t.subrange(k, e)) == (if empty {
            e == j
        } else {
            j <= e && cat(cm(), etag_named(t.subrange(k + 1, ne)))(t.subrange(j, e))
        }),
{
    let nm = t.subrange(k + 1, ne);
    if !empty {
        lemma_stag_name(t, k, j, ne);
    }
    assert forall|e: int| k <= e <= t.len() implies #[trigger] etm()(t.subrange(k, e)) == (if empty {
        e == j
    } else {
        j <= e && cat(cm(), etag_named(nm))(t.subrange(j, e))
    }) by {
        let w = t.subrange(k, e);
        lemma_element_match_fixpoint(w);
        if !p_empty_elem_tag()(w) && element_match_with(etm())(w) {
            let n = choose|n: Seq<u32>| p_name_grammar()(n) && #[trigger] cat(stag_named(n), cat(content_with(etm()), etag_named(n)))(w);
            let q = lemma_mid(stag_named(n), cat(content_with(etm()), etag_named(n)), t, k, e);
            lemma_named_sub(n);
            assert(p_stag()(t.subrange(k, q)));
        }
        if !empty && j <= e && cat(cm(), etag_named(nm))(t.subrange(j, e)) {
            lemma_cat_at(stag_named(nm), cat(cm(), etag_named(nm)), t, k, j, e);
        }
    }
}

/// The items from `k`, where a tag was found, are the constraint's elements there.
proof fn lemma_items_at_tag(t: Seq<u32>, k: int, j: int, ne: int, empty: bool, x: int)
    requires
        tag_at(t, k, j, ne, empty),
        k <= x <= t.len(),
    ensures
        item_with(etm())(t.subrange(k, x)) == etm()(t.subrange(k, x)),
        t[k] == 0x3C,
        name_start_char()(t[k + 1]),
{
    let w = t.subrange(k, x);
    lemma_name_grammar(t.subrange(k + 1, ne));
    assert(t.subrange(k + 1, ne)[0] == t[k + 1]);
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    if empty {
        crate::seq::lemma_lit_char(str("<"), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))), t, k, j, 0);
    } else {
        crate::seq::lemma_lit_char(str("<"), cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))), t, k, j, 0);
    }
    lemma_item_starts(w);
    if w.len() >= 2 {
        assert(w[0] == t[k] && w[1] == t[k + 1]);
    } else if w.len() == 1 {
        assert(w[0] == t[k]);
    }
}

/// `lemma_content_item` in the positions of `t`, where what follows the content does not span
/// `t[k..e]`.
proof fn lemma_content_item_at(cd: Lang, it: Lang, x: Lang, c: spec_fn(u32) -> bool, t: Seq<u32>, k: int, e: int)
    requires
        all_in_class(cd, c),
        starts_outside(it, c),
        0 <= k < e <= t.len(),
        !c(t[k]),
        !x(t.subrange(k, e)),
    ensures
        cat(content_of(cd, it), x)(t.subrange(k, e)) == exists|q: int|
            k < q <= e && #[trigger] it(t.subrange(k, q)) && cat(content_of(cd, it), x)(t.subrange(q, e)),
{
    let z = t.subrange(k, e);
    let r = cat(content_of(cd, it), x);
    lemma_content_item(cd, it, x, c, z);
    if r(z) {
        let p = choose|p: int| 1 <= p <= z.len() && #[trigger] it(z.subrange(0, p)) && r(z.subrange(p, z.len() as int));
        assert(z.subrange(0, p) =~= t.subrange(k, k + p));
        assert(z.subrange(p, z.len() as int) =~= t.subrange(k + p, e));
    }
    if exists|q: int| k < q <= e && #[trigger] it(t.subrange(k, q)) && r(t.subrange(q, e)) {
        let q = choose|q: int| k < q <= e && #[trigger] it(t.subrange(k, q)) && r(t.subrange(q, e));
        assert(z.subrange(0, q - k) =~= t.subrange(k, q));
        assert(z.subrange(q - k, z.len() as int) =~= t.subrange(q, e));
    }
}

/// What is left inside `ns` from a tag at `k` up to `e` is an element there, then what is left
/// after it.
#[verifier::spinoff_prover]
proof fn lemma_m_tag_item(t: Seq<u32>, k: int, j: int, ne: int, empty: bool, ns: Seq<Seq<u32>>, e: int)
    requires
        ns.len() > 0,
        tag_at(t, k, j, ne, empty),
        k < e <= t.len(),
    ensures
        remm(ns)(t.subrange(k, e)) == exists|q: int|
            k < q <= e && #[trigger] etm()(t.subrange(k, q)) && remm(ns)(t.subrange(q, e)),
{
    let it = item_with(etm());
    let r = remm(ns);
    let z = t.subrange(k, e);
    lemma_items_at_tag(t, k, j, ne, empty, e);
    assert(!not_lt_amp()(t[k]));
    assert(all_in_class(p_char_data(), not_lt_amp()) && starts_outside(it, not_lt_amp()) && r == cat(content_of(p_char_data(), it), xm(ns)) && !xm(ns)(z)) by {
        lemma_m_facts(ns);
        if xm(ns)(z) {
            assert(z[1] == t[k + 1]);
        }
    }
    lemma_content_item_at(p_char_data(), it, xm(ns), not_lt_amp(), t, k, e);
    if r(z) {
        let q = choose|q: int| k < q <= e && #[trigger] it(t.subrange(k, q)) && r(t.subrange(q, e));
        lemma_items_at_tag(t, k, j, ne, empty, q);
        assert(etm()(t.subrange(k, q)));
    }
    if exists|q: int| k < q <= e && #[trigger] etm()(t.subrange(k, q)) && r(t.subrange(q, e)) {
        let q = choose|q: int| k < q <= e && #[trigger] etm()(t.subrange(k, q)) && r(t.subrange(q, e));
        lemma_items_at_tag(t, k, j, ne, empty, q);
        assert(it(t.subrange(k, q)));
    }
}

/// `lemma_m_tag` for a start tag, up to one end `e`: the element's content and end tag come before
/// what is left inside `ns`.
#[verifier::spinoff_prover]
proof fn lemma_m_tag_open(t: Seq<u32>, k: int, j: int, ne: int, ns: Seq<Seq<u32>>, e: int)
    requires
        ns.len() > 0,
        tag_at(t, k, j, ne, false),
        k < e <= t.len(),
    ensures
        remm(ns)(t.subrange(k, e)) == (j <= e && remm(ns.push(t.subrange(k + 1, ne)))(t.subrange(j, e))),
{
    let nm = t.subrange(k + 1, ne);
    let et = etag_named(nm);
    lemma_m_tag_item(t, k, j, ne, false, ns, e);
    lemma_etm_tag(t, k, j, ne, false);
    lemma_remm_push(ns, nm);
    if j <= e {
        lemma_cat_assoc(cm(), et, remm(ns), t.subrange(j, e));
    }
    if remm(ns)(t.subrange(k, e)) {
        let q = choose|q: int| k < q <= e && #[trigger] etm()(t.subrange(k, q)) && remm(ns)(t.subrange(q, e));
        lemma_cat_at(cat(cm(), et), remm(ns), t, j, q, e);
    }
    if j <= e && remm(ns.push(nm))(t.subrange(j, e)) {
        let q = lemma_mid(cat(cm(), et), remm(ns), t, j, e);
        assert(etm()(t.subrange(k, q)));
    }
}

/// A tag inside `ns` from `k` to `j`: an empty-element tag is an item, and a start tag opens one
/// more element, with its name.
#[verifier::spinoff_prover]
pub proof fn lemma_m_tag(t: Seq<u32>, k: int, j: int, ne: int, empty: bool, ns: Seq<Seq<u32>>)
    requires
        ns.len() > 0,
        tag_at(t, k, j, ne, empty),
    ensures
        empty ==> m_step(t, k, ns, j, ns),
        !empty ==> m_step(t, k, ns, j, ns.push(t.subrange(k + 1, ne))),
{
    let nm = t.subrange(k + 1, ne);
    assert forall|e: int| k <= e <= t.len() implies #[trigger] remm(ns)(t.subrange(k, e)) == (j <= e && (if empty {
        remm(ns)
    } else {
        remm(ns.push(nm))
    })(t.subrange(j, e))) by {
        if e == k {
            lemma_remm_empty(ns, t.subrange(k, e));
        } else if empty {
            lemma_m_tag_item(t, k, j, ne, empty, ns, e);
            lemma_etm_tag(t, k, j, ne, empty);
            if j <= e {
                assert(etm()(t.subrange(k, j)));
            }
        } else {
            lemma_m_tag_open(t, k, j, ne, ns, e);
        }
    }
}

/// The element from `i`, where its first tag was found: it matches the constraint and ends at `e`
/// exactly when what is left inside it spans `t[j..e]`.
pub proof fn lemma_m_root(t: Seq<u32>, i: int, j: int, ne: int, empty: bool)
    requires
        tag_at(t, i, j, ne, empty),
    ensures
        empty ==> forall|e: int| i <= e <= t.len() ==> #[trigger] etm()(t.subrange(i, e)) == (j <= e && remm(
            Seq::empty(),
        )(t.subrange(j, e))),
        !empty ==> forall|e: int| i <= e <= t.len() ==> #[trigger] etm()(t.subrange(i, e)) == (j <= e && remm(
            seq![t.subrange(i + 1, ne)],
        )(t.subrange(j, e))),
{
    lemma_etm_tag(t, i, j, ne, empty);
    let nm = t.subrange(i + 1, ne);
    let ns = seq![nm];
    assert(ns.drop_last() =~= Seq::<Seq<u32>>::empty());
    let et = etag_named(nm);
    let r0 = remm(Seq::<Seq<u32>>::empty());
    assert forall|w: Seq<u32>| #[trigger] cat(et, r0)(w) == et(w) by {
        if cat(et, r0)(w) {
            let n = w.len() as int;
            assert(w.subrange(0, n) =~= w);
            let q = lemma_mid(et, r0, w, 0, n);
        }
        if et(w) {
            assert(w.subrange(w.len() as int, w.len() as int).len() == 0);
            assert(w.subrange(0, w.len() as int) =~= w);
        }
    }
    assert(cat(et, r0) =~= et);
    assert forall|e: int| i <= e <= t.len() implies #[trigger] etm()(t.subrange(i, e)) == (j <= e && (if empty {
        r0
    } else {
        remm(ns)
    })(t.subrange(j, e))) by {
        if empty && j <= e {
            assert(r0(t.subrange(j, e)) == (e == j));
        }
    }
}

// --- The walk -------------------------------------------------------------------------------------

/// The events cover `[i, j)` in order: each one lies inside it.
proof fn lemma_tiles_within(t: Seq<u32>, evs: Seq<Event>, i: int, j: int, q: int)
    requires
        tiles(t, evs, i, j),
        0 <= q < evs.len(),
    ensures
        i <= evs[q].start < evs[q].end <= j,
    decreases evs.len() - q,
{
    lemma_tiles_from(t, evs, i, j, q);
    if q + 1 < evs.len() {
        lemma_tiles_within(t, evs, i, j, q + 1);
        assert(event_ok(t, evs[q + 1]));
    }
    assert(event_ok(t, evs[q]));
}

/// Each event starts at or after `i`.
proof fn lemma_tiles_from(t: Seq<u32>, evs: Seq<Event>, i: int, j: int, q: int)
    requires
        tiles(t, evs, i, j),
        0 <= q < evs.len(),
    ensures
        i <= evs[q].start,
    decreases q,
{
    if q > 0 {
        lemma_tiles_from(t, evs, i, j, q - 1);
        assert(event_ok(t, evs[q - 1]));
    }
}

/// A tag's event gives the facts of `tag_at`.
pub proof fn lemma_event_tag(t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
        ev.kind == Kind::STag || ev.kind == Kind::EmptyTag,
    ensures
        tag_at(t, ev.start as int, ev.end as int, ev.name_end as int, ev.kind == Kind::EmptyTag),
{
}

/// A reference, CDATA section, PI or comment from `k` to `p`: the only item there, and it ends at
/// `p`.
proof fn lemma_event_leaf(t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
        ev.kind == Kind::Ref || ev.kind == Kind::CData || ev.kind == Kind::PI || ev.kind == Kind::Comment,
    ensures
        ev.start + 1 < t.len(),
        !not_lt_amp()(t[ev.start as int]),
        t[ev.start as int] == 0x3C ==> t[ev.start + 1] != 0x2F,
        forall|x: int| ev.start <= x <= t.len() ==> #[trigger] item_with(etm())(t.subrange(ev.start as int, x)) == (x
            == ev.end),
{
    let k = ev.start as int;
    let p = ev.end as int;
    lemma_etm_sub();
    lemma_element_like();
    lemma_item_starts(t.subrange(k, p));
    assert(t.subrange(k, p)[0] == t[k]);
    assert(t.subrange(k, p)[1] == t[k + 1]);
    assert forall|x: int| k <= x <= t.len() implies #[trigger] item_with(etm())(t.subrange(k, x)) == (x == p) by {
        let w = t.subrange(k, x);
        lemma_item_starts(w);
        if w.len() >= 1 {
            assert(w[0] == t[k]);
        }
        if w.len() >= 2 {
            assert(w[1] == t[k + 1]);
        }
        if etm()(w) {
            assert(p_element()(w));
        }
    }
}

/// The first event of an element is its first tag.
pub proof fn lemma_first_tag(t: Seq<u32>, ev: Event, j: int)
    requires
        event_ok(t, ev),
        ev.start <= j <= t.len(),
        p_element()(t.subrange(ev.start as int, j)),
    ensures
        ev.kind == Kind::STag || ev.kind == Kind::EmptyTag,
{
    let k = ev.start as int;
    let p = ev.end as int;
    crate::document::lemma_element_head(t.subrange(k, j));
    assert(t.subrange(k, j)[0] == t[k] && t.subrange(k, j)[1] == t[k + 1]);
    lemma_item_starts(t.subrange(k, p));
    assert(t.subrange(k, p)[0] == t[k]);
    if ev.kind == Kind::ETag {
        crate::element::lemma_etag_starts(t.subrange(k, p));
        assert(t.subrange(k, p)[1] == t[k + 1]);
    } else if ev.kind == Kind::CharData {
        assert(not_lt_amp()(t[k]));
    } else if ev.kind != Kind::Ref && ev.kind != Kind::STag && ev.kind != Kind::EmptyTag {
        assert(t.subrange(k, p)[1] == t[k + 1]);
    }
}

/// Whether `t[a..b]` and `t[c..d]` are the same text. At most `d - c + 2` steps.
fn same_text(t: &[u32], a: usize, b: usize, c: usize, d: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        c <= d <= t@.len(),
    ensures
        r.0 == (t@.subrange(a as int, b as int) == t@.subrange(c as int, d as int)),
        r.1@ <= d - c + 2,
{
    if b - a != d - c {
        proof {
            assert(t@.subrange(a as int, b as int).len() != t@.subrange(c as int, d as int).len());
        }
        return (false, Ghost(1));
    }
    let len = b - a;
    let mut q: usize = 0;
    while q < len
        invariant
            len == b - a,
            len == d - c,
            a <= b <= t@.len(),
            c <= d <= t@.len(),
            q <= len,
            forall|p: int| #![trigger t@[a + p]] 0 <= p < q ==> t@[a + p] == t@[c + p],
        decreases len - q,
    {
        if t[a + q] != t[c + q] {
            proof {
                assert(t@.subrange(a as int, b as int)[q as int] == t@[a + q]);
                assert(t@.subrange(c as int, d as int)[q as int] == t@[c + q]);
            }
            return (false, Ghost((q + 2) as nat));
        }
        q += 1;
    }
    proof {
        assert(t@.subrange(a as int, b as int) =~= t@.subrange(c as int, d as int)) by {
            assert forall|p: int| 0 <= p < len implies t@.subrange(a as int, b as int)[p] == t@.subrange(c as int, d as int)[p] by {
                assert(t@.subrange(a as int, b as int)[p] == t@[a + p]);
                assert(t@.subrange(c as int, d as int)[p] == t@[c + p]);
            }
        }
    }
    (true, Ghost((len + 2) as nat))
}

/// The element from `i`, read up to `k`, inside the open elements named `ns`: it matches the
/// constraint and ends at `e` exactly when what is left spans `t[k..e]`.
pub open spec fn at_m(t: Seq<u32>, i: int, k: int, ns: Seq<Seq<u32>>) -> bool {
    forall|e: int| i <= e <= t.len() ==> #[trigger] etm()(t.subrange(i, e)) == (k <= e && remm(ns)(t.subrange(k, e)))
}

/// The open names on the stack are the texts of their spans, each a [5] `Name`.
pub open spec fn names_of(t: Seq<u32>, st: Seq<(usize, usize)>, ns: Seq<Seq<u32>>) -> bool {
    &&& st.len() == ns.len()
    &&& forall|x: int| #![trigger st[x]] 0 <= x < st.len() ==> st[x].0 <= st[x].1 <= t.len() && ns[x] == t.subrange(
        st[x].0 as int,
        st[x].1 as int,
    ) && p_name_grammar()(ns[x])
}

/// The open names after the event `ev`, inside `ns`: a start tag pushes its name, an end tag pops
/// the innermost one.
pub open spec fn next_ns(t: Seq<u32>, ev: Event, ns: Seq<Seq<u32>>) -> Seq<Seq<u32>> {
    match ev.kind {
        Kind::STag => ns.push(t.subrange(ev.start + 1, ev.name_end as int)),
        Kind::ETag => ns.drop_last(),
        _ => ns,
    }
}

/// One event of the walk, inside at least one open element: the state goes on from its end. For an
/// end tag, its name is the innermost one.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_walk_step(t: Seq<u32>, i: int, ev: Event, ns: Seq<Seq<u32>>)
    requires
        0 <= i <= ev.start,
        event_ok(t, ev),
        at_m(t, i, ev.start as int, ns),
        ns.len() > 0,
        p_name_grammar()(ns.last()),
        ev.kind == Kind::ETag ==> ns.last() == t.subrange(ev.start + 2, ev.name_end as int),
    ensures
        at_m(t, i, ev.end as int, next_ns(t, ev, ns)),
{
    let k = ev.start as int;
    let p = ev.end as int;
    match ev.kind {
        Kind::CharData => {
            lemma_m_cd(t, k, p, ns);
        },
        Kind::STag => {
            lemma_event_tag(t, ev);
            lemma_m_tag(t, k, p, ev.name_end as int, false, ns);
        },
        Kind::EmptyTag => {
            lemma_event_tag(t, ev);
            lemma_m_tag(t, k, p, ev.name_end as int, true, ns);
        },
        Kind::ETag => {
            lemma_m_etag(t, k, p, ev.name_end as int, ns);
        },
        _ => {
            lemma_event_leaf(t, ev);
            lemma_m_item(t, k, p, ns, kind_lang(ev.kind));
        },
    }
    let ns2 = next_ns(t, ev, ns);
    assert(m_step(t, k, ns, p, ns2));
    assert forall|e: int| i <= e <= t.len() implies #[trigger] etm()(t.subrange(i, e)) == (p <= e && remm(ns2)(
        t.subrange(p, e),
    )) by {
        if k <= e {
            assert(remm(ns)(t.subrange(k, e)) == (p <= e && remm(ns2)(t.subrange(p, e))));
        }
    }
}

/// An end tag whose name is not the innermost one: the element does not match the constraint.
proof fn lemma_walk_mismatch(t: Seq<u32>, i: int, ev: Event, ns: Seq<Seq<u32>>, j: int)
    requires
        0 <= i <= ev.start,
        i <= j <= t.len(),
        event_ok(t, ev),
        ev.kind == Kind::ETag,
        at_m(t, i, ev.start as int, ns),
        ns.len() > 0,
        p_name_grammar()(ns.last()),
        ns.last() != t.subrange(ev.start + 2, ev.name_end as int),
    ensures
        !etm()(t.subrange(i, j)),
{
    lemma_m_etag(t, ev.start as int, ev.end as int, ev.name_end as int, ns);
    if ev.start <= j {
        assert(!remm(ns)(t.subrange(ev.start as int, j)));
    }
}

/// The event `q` of a tiling: it matches its production, lies inside `[i, j)`, starts where the
/// one before ends, and the last one ends at `j`.
pub proof fn lemma_ev_at(t: Seq<u32>, evs: Seq<Event>, i: int, j: int, q: int)
    requires
        tiles(t, evs, i, j),
        0 <= q < evs.len(),
    ensures
        event_ok(t, evs[q]),
        i <= evs[q].start < evs[q].end <= j,
        q > 0 ==> evs[q].start == evs[q - 1].end,
        q == 0 ==> evs[q].start == i,
        q == evs.len() - 1 ==> evs[q].end == j,
        evs[q].kind == Kind::ETag ==> evs[q].start + 2 < evs[q].name_end <= evs[q].end,
        evs[q].kind == Kind::STag ==> evs[q].start + 1 < evs[q].name_end <= evs[q].end,
{
    lemma_tiles_within(t, evs, i, j, q);
    assert(event_ok(t, evs[q]));
    if q > 0 {
        assert(evs[q - 1].end == evs[(q - 1) + 1].start);
    }
}

/// A tiling of a non-empty span has an event.
pub proof fn lemma_tiles_nonempty(t: Seq<u32>, evs: Seq<Event>, i: int, j: int)
    requires
        tiles(t, evs, i, j),
        i < j,
    ensures
        evs.len() > 0,
{
}

/// The start of the walk, from the element's first event.
proof fn lemma_walk_start(t: Seq<u32>, i: int, j: int, e0: Event)
    requires
        event_ok(t, e0),
        e0.start == i,
        e0.end <= j <= t.len(),
        p_element()(t.subrange(i, j)),
    ensures
        e0.kind == Kind::STag || e0.kind == Kind::EmptyTag,
        e0.kind == Kind::STag ==> e0.start + 1 < e0.name_end <= t.len() && p_name_grammar()(t.subrange(e0.start + 1, e0.name_end as int)),
        at_m(t, i, e0.end as int, if e0.kind == Kind::STag { seq![t.subrange(e0.start + 1, e0.name_end as int)] } else { Seq::empty() }),
{
    lemma_first_tag(t, e0, j);
    lemma_event_tag(t, e0);
    lemma_m_root(t, i, e0.end as int, e0.name_end as int, e0.kind == Kind::EmptyTag);
}

/// The stack and the names after pushing a name.
proof fn lemma_names_push(t: Seq<u32>, st: Seq<(usize, usize)>, ns: Seq<Seq<u32>>, a: usize, b: usize)
    requires
        names_of(t, st, ns),
        a <= b <= t.len(),
        p_name_grammar()(t.subrange(a as int, b as int)),
    ensures
        names_of(t, st.push((a, b)), ns.push(t.subrange(a as int, b as int))),
{
    let st2 = st.push((a, b));
    let ns2 = ns.push(t.subrange(a as int, b as int));
    assert forall|x: int| #![trigger st2[x]] 0 <= x < st2.len() implies st2[x].0 <= st2[x].1 <= t.len() && ns2[x]
        == t.subrange(st2[x].0 as int, st2[x].1 as int) && p_name_grammar()(ns2[x]) by {
        if x < st.len() {
            assert(st2[x] == st[x]);
            assert(ns2[x] == ns[x]);
        }
    }
}

/// The stack and the names after popping the innermost name.
proof fn lemma_names_pop(t: Seq<u32>, st: Seq<(usize, usize)>, ns: Seq<Seq<u32>>)
    requires
        names_of(t, st, ns),
        st.len() > 0,
    ensures
        names_of(t, st.drop_last(), ns.drop_last()),
{
    let st2 = st.drop_last();
    let ns2 = ns.drop_last();
    assert forall|x: int| #![trigger st2[x]] 0 <= x < st2.len() implies st2[x].0 <= st2[x].1 <= t.len() && ns2[x]
        == t.subrange(st2[x].0 as int, st2[x].1 as int) && p_name_grammar()(ns2[x]) by {
        assert(st2[x] == st[x]);
        assert(ns2[x] == ns[x]);
    }
}

/// The innermost name is the text of the top span.
proof fn lemma_names_top(t: Seq<u32>, st: Seq<(usize, usize)>, ns: Seq<Seq<u32>>)
    requires
        names_of(t, st, ns),
        st.len() > 0,
    ensures
        ns.len() > 0,
        st.last().0 <= st.last().1 <= t.len(),
        ns.last() == t.subrange(st.last().0 as int, st.last().1 as int),
        p_name_grammar()(ns.last()),
{
    assert(st.last() == st[st.len() - 1]);
}

/// Outside all open elements with text left to read, the element does not match.
proof fn lemma_walk_out(t: Seq<u32>, i: int, k: int, j: int)
    requires
        at_m(t, i, k, Seq::empty()),
        0 <= i <= k < j <= t.len(),
    ensures
        !etm()(t.subrange(i, j)),
{
    assert(!remm(Seq::<Seq<u32>>::empty())(t.subrange(k, j)));
}

/// At the end of the events, the element matches exactly when no element is left open.
proof fn lemma_walk_end(t: Seq<u32>, i: int, j: int, ns: Seq<Seq<u32>>)
    requires
        at_m(t, i, j, ns),
        0 <= i <= j <= t.len(),
    ensures
        etm()(t.subrange(i, j)) == (ns.len() == 0),
{
    lemma_remm_empty(ns, t.subrange(j, j));
}

/// WFC Element Type Match on the element `t[el_start..el_end]`, read off its events: start tags push
/// their names, end tags pop them after comparing. At most nine steps per character plus 22.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn events_match(t: &[u32], evs: &[Event], Ghost(el_start): Ghost<int>, Ghost(el_end): Ghost<int>) -> (r: (bool, Ghost<nat>))
    requires
        0 <= el_start <= el_end <= t@.len(),
        p_element()(t@.subrange(el_start, el_end)),
        tiles(t@, evs@, el_start, el_end),
    ensures
        r.0 == etm()(t@.subrange(el_start, el_end)),
        r.1@ <= 9 * (el_end - el_start) + 22,
{
    hide(at_m);
    hide(tiles);
    hide(event_ok);
    hide(etm);
    let ghost i = el_start;
    let ghost j = el_end;
    let n = evs.len();
    proof {
        crate::document::lemma_element_head(t@.subrange(i as int, j as int));
        lemma_tiles_nonempty(t@, evs@, i as int, j as int);
    }
    let e0 = evs[0];
    proof {
        lemma_ev_at(t@, evs@, i as int, j as int, 0);
        lemma_walk_start(t@, i as int, j as int, e0);
    }
    // The stack grows as a `Vec` does: 16 up front, and 4 for each push.
    let mut st: Vec<(usize, usize)> = Vec::new();
    let ghost mut ns: Seq<Seq<u32>> = Seq::empty();
    proof {
        reveal(names_of);
    }
    if let Kind::STag = e0.kind {
            proof {
                lemma_names_push(t@, st@, ns, (e0.start + 1) as usize, e0.name_end);
                ns = ns.push(t@.subrange(e0.start + 1, e0.name_end as int));
                assert(ns =~= seq![t@.subrange(e0.start + 1, e0.name_end as int)]);
            }
            st.push((e0.start + 1, e0.name_end));
        }
    let ghost mut cost: nat = 22;
    let mut q: usize = 1;
    let ghost mut k = e0.end;
    loop
        invariant
            n == evs@.len(),
            0 <= i == el_start,
            j == el_end,
            j <= t@.len(),
            tiles(t@, evs@, i as int, j as int),
            1 <= q <= n,
            k == evs@[q - 1].end,
            i < k <= j,
            names_of(t@, st@, ns),
            at_m(t@, i as int, k as int, ns),
            cost <= 9 * (k - i) + 13,
        decreases n - q,
    {
        proof {
            lemma_ev_at(t@, evs@, i as int, j as int, (q - 1) as int);
        }
        if q == n {
            proof {
                lemma_walk_end(t@, i as int, j as int, ns);
            }
            return (st.is_empty(), Ghost(cost + 1));
        }
        let ev = evs[q];
        proof {
            lemma_ev_at(t@, evs@, i as int, j as int, q as int);
        }
        if st.is_empty() {
            proof {
                assert(ns =~= Seq::<Seq<u32>>::empty());
                lemma_walk_out(t@, i as int, k as int, j as int);
            }
            return (false, Ghost(cost + 1));
        }
        let ghost ns0 = ns;
        proof {
            lemma_names_top(t@, st@, ns0);
        }
        let ghost mut c1: nat = 2;
        match ev.kind {
            Kind::ETag => {
                let top = st[st.len() - 1];
                let (same, Ghost(cs)) = same_text(t, top.0, top.1, ev.start + 2, ev.name_end);
                if !same {
                    proof {
                        lemma_walk_mismatch(t@, i as int, ev, ns0, j as int);
                    }
                    return (false, Ghost(cost + cs + 2));
                }
                proof {
                    lemma_names_pop(t@, st@, ns0);
                    cost = cost + cs;
                }
                st.pop();
            },
            Kind::STag => {
                proof {
                    reveal(event_ok);
                    lemma_names_push(t@, st@, ns0, (ev.start + 1) as usize, ev.name_end);
                }
                st.push((ev.start + 1, ev.name_end));
                proof {
                c1 = 6;
            }
            },
            _ => {},
        }
        proof {
            lemma_walk_step(t@, i as int, ev, ns0);
            ns = next_ns(t@, ev, ns0);
            cost = cost + c1;
        }
        proof {
            k = ev.end;
        }
        q += 1;
    }
}

/// WFC Element Type Match on the document element of `b` (`events_match`).
pub fn type_match(t: &[u32], b: &Body) -> (r: (bool, Ghost<nat>))
    requires
        body_ok(t@, *b),
    ensures
        r.0 == etm()(t@.subrange(b.el_start as int, b.el_end as int)),
        r.1@ <= 9 * (b.el_end - b.el_start) + 22,
{
    events_match(t, b.events.as_slice(), Ghost(b.el_start as int), Ghost(b.el_end as int))
}

} // verus!
