//! **The document element's entity names, read off its references** (decision 0027, follow-up):
//! `entities::element_in(ok)`, an [39] `element` whose entity references, in content and in
//! attribute values, all name an entity in `ok`, holds of an element exactly when every name in
//! its references (`expansion::element_refs`) is in `ok` (`lemma_element_in_refs`).
//!
//! `lw(l, t, ok)` says that a string is in the language `l` exactly when the traced grammar `t`
//! has a trace of it whose names are all in `ok` (`pok`). It is `interp::refscan::tagree` with
//! the condition on the trace, and goes through the combinators the same way (`lemma_lw_cat` and
//! the rest), up through the element at each depth (`lemma_lw_element_at`). Its leaves are the
//! entity references: `entity_ref_in(ok)` against `name_leaf`, whose trace is the one name.

#[cfg(verus_only)]
use pruvo_xml_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::p_char_data;
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{att_value_char_dquote, att_value_char_squote, p_s};
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_element, p_etag};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{
    att_value_in, attribute_in, content_in_with, element_in, element_in_at, element_in_with,
    empty_elem_tag_in, entity_ref_in, reference_in, stag_in,
};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    att_value_t, attribute_t, content_t_with, element_refs, element_t_at, element_t_with,
    empty_elem_tag_t, name_leaf, nothing, ref_name, reference_t, stag_t,
};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::p_eq;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use vstd::prelude::*;

verus! {

/// Every name in the trace `o` is in `ok`.
pub open spec fn pok(ok: spec_fn(Seq<u32>) -> bool, o: Seq<RefT>) -> bool {
    forall|k: int| 0 <= k < o.len() ==> #[trigger] ok(o[k].1)
}

/// A string is in `l` exactly when `t` has a trace of it with every name in `ok`.
pub open spec fn lw(l: Lang, t: Traced<RefT>, ok: spec_fn(Seq<u32>) -> bool) -> bool {
    forall|s: Seq<u32>| #![trigger l(s)] l(s) <==> exists|o: Seq<RefT>| #[trigger] t(s, o) && pok(ok, o)
}

/// No emitter.
pub open spec fn np() -> spec_fn(Seq<u32>) -> Seq<RefT> {
    nothing::<RefT>()
}

/// `pok` of a concatenation is `pok` of its parts.
proof fn lemma_pok_cat(ok: spec_fn(Seq<u32>) -> bool, o: Seq<RefT>, j: int)
    requires
        0 <= j <= o.len(),
    ensures
        pok(ok, o) <==> pok(ok, o.subrange(0, j)) && pok(ok, o.subrange(j, o.len() as int)),
{
    if pok(ok, o.subrange(0, j)) && pok(ok, o.subrange(j, o.len() as int)) {
        assert forall|k: int| 0 <= k < o.len() implies #[trigger] ok(o[k].1) by {
            if k < j {
                assert(o.subrange(0, j)[k] == o[k]);
            } else {
                assert(o.subrange(j, o.len() as int)[k - j] == o[k]);
            }
        }
    }
    if pok(ok, o) {
        assert forall|k: int| 0 <= k < j implies #[trigger] ok(o.subrange(0, j)[k].1) by {
            assert(o.subrange(0, j)[k] == o[k]);
        }
        assert forall|k: int| 0 <= k < o.len() - j implies #[trigger] ok(o.subrange(j, o.len() as int)[k].1) by {
            assert(o.subrange(j, o.len() as int)[k] == o[k + j]);
        }
    }
}

proof fn lemma_lw_lang(l: Lang, ok: spec_fn(Seq<u32>) -> bool)
    ensures
        lw(l, t_lang(l, np()), ok),
{
    assert forall|s: Seq<u32>| #![trigger l(s)] l(s) <==> exists|o: Seq<RefT>| #[trigger] t_lang(l, np())(s, o) && pok(ok, o) by {
        if l(s) {
            assert(t_lang(l, np())(s, Seq::<RefT>::empty()) && pok(ok, Seq::<RefT>::empty()));
        }
    }
}

proof fn lemma_lw_cat(a: Traced<RefT>, b: Traced<RefT>, la: Lang, lb: Lang, ok: spec_fn(Seq<u32>) -> bool)
    requires
        lw(la, a, ok),
        lw(lb, b, ok),
    ensures
        lw(cat(la, lb), t_cat(a, b), ok),
{
    assert forall|s: Seq<u32>| #![trigger cat(la, lb)(s)] cat(la, lb)(s) <==> exists|o: Seq<RefT>| #[trigger] t_cat(a, b)(s, o) && pok(ok, o) by {
        if exists|o: Seq<RefT>| #[trigger] t_cat(a, b)(s, o) && pok(ok, o) {
            let o = choose|o: Seq<RefT>| #[trigger] t_cat(a, b)(s, o) && pok(ok, o);
            let (i, j) = choose|i: int, j: int|
                0 <= i <= s.len() && 0 <= j <= o.len() && a(s.subrange(0, i), o.subrange(0, j)) && b(
                    s.subrange(i, s.len() as int),
                    o.subrange(j, o.len() as int),
                );
            lemma_pok_cat(ok, o, j);
            assert(la(s.subrange(0, i)));
            assert(lb(s.subrange(i, s.len() as int)));
        }
        if cat(la, lb)(s) {
            let i = choose|i: int| 0 <= i <= s.len() && la(s.subrange(0, i)) && lb(s.subrange(i, s.len() as int));
            let oa = choose|o: Seq<RefT>| #[trigger] a(s.subrange(0, i), o) && pok(ok, o);
            let ob = choose|o: Seq<RefT>| #[trigger] b(s.subrange(i, s.len() as int), o) && pok(ok, o);
            let o = oa + ob;
            assert(o.subrange(0, oa.len() as int) =~= oa);
            assert(o.subrange(oa.len() as int, o.len() as int) =~= ob);
            lemma_pok_cat(ok, o, oa.len() as int);
            assert(t_cat(a, b)(s, o));
        }
    }
}

proof fn lemma_lw_alt(a: Traced<RefT>, b: Traced<RefT>, la: Lang, lb: Lang, ok: spec_fn(Seq<u32>) -> bool)
    requires
        lw(la, a, ok),
        lw(lb, b, ok),
    ensures
        lw(alt(la, lb), t_alt(a, b), ok),
{
    assert forall|s: Seq<u32>| #![trigger alt(la, lb)(s)] alt(la, lb)(s) <==> exists|o: Seq<RefT>| #[trigger] t_alt(a, b)(s, o) && pok(ok, o) by {
        if la(s) {
            let o = choose|o: Seq<RefT>| #[trigger] a(s, o) && pok(ok, o);
            assert(t_alt(a, b)(s, o));
        }
        if lb(s) {
            let o = choose|o: Seq<RefT>| #[trigger] b(s, o) && pok(ok, o);
            assert(t_alt(a, b)(s, o));
        }
        if exists|o: Seq<RefT>| #[trigger] t_alt(a, b)(s, o) && pok(ok, o) {
            let o = choose|o: Seq<RefT>| #[trigger] t_alt(a, b)(s, o) && pok(ok, o);
            if a(s, o) {
                assert(la(s));
            } else {
                assert(lb(s));
            }
        }
    }
}

proof fn lemma_lw_opt(a: Traced<RefT>, la: Lang, ok: spec_fn(Seq<u32>) -> bool)
    requires
        lw(la, a, ok),
    ensures
        lw(opt(la), t_opt(a), ok),
{
    assert forall|s: Seq<u32>| #![trigger opt(la)(s)] opt(la)(s) <==> exists|o: Seq<RefT>| #[trigger] t_opt(a)(s, o) && pok(ok, o) by {
        if s.len() == 0 {
            assert(t_opt(a)(s, Seq::<RefT>::empty()) && pok(ok, Seq::<RefT>::empty()));
        } else if la(s) {
            let o = choose|o: Seq<RefT>| #[trigger] a(s, o) && pok(ok, o);
            assert(t_opt(a)(s, o));
        }
        if exists|o: Seq<RefT>| #[trigger] t_opt(a)(s, o) && pok(ok, o) {
            let o = choose|o: Seq<RefT>| #[trigger] t_opt(a)(s, o) && pok(ok, o);
            if s.len() > 0 {
                assert(a(s, o));
            }
        }
    }
}

proof fn lemma_lw_in_star(a: Traced<RefT>, la: Lang, ok: spec_fn(Seq<u32>) -> bool, s: Seq<u32>)
    requires
        lw(la, a, ok),
    ensures
        in_star(la, s) <==> exists|o: Seq<RefT>| #[trigger] in_t_star(a, s, o) && pok(ok, o),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(in_t_star(a, s, Seq::<RefT>::empty()) && pok(ok, Seq::<RefT>::empty()));
    } else {
        if exists|o: Seq<RefT>| #[trigger] in_t_star(a, s, o) && pok(ok, o) {
            let o = choose|o: Seq<RefT>| #[trigger] in_t_star(a, s, o) && pok(ok, o);
            let (i, j) = choose|i: int, j: int|
                1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a(s.subrange(0, i), o.subrange(0, j))
                    && in_t_star(a, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
            lemma_pok_cat(ok, o, j);
            lemma_lw_in_star(a, la, ok, s.subrange(i, s.len() as int));
            assert(la(s.subrange(0, i)));
            assert(in_star(la, s.subrange(i, s.len() as int)));
        }
        if in_star(la, s) {
            let i = choose|i: int| 1 <= i <= s.len() && #[trigger] la(s.subrange(0, i)) && in_star(la, s.subrange(i, s.len() as int));
            lemma_lw_in_star(a, la, ok, s.subrange(i, s.len() as int));
            let oa = choose|o: Seq<RefT>| #[trigger] a(s.subrange(0, i), o) && pok(ok, o);
            let ob = choose|o: Seq<RefT>| #[trigger] in_t_star(a, s.subrange(i, s.len() as int), o) && pok(ok, o);
            let o = oa + ob;
            assert(o.subrange(0, oa.len() as int) =~= oa);
            assert(o.subrange(oa.len() as int, o.len() as int) =~= ob);
            lemma_pok_cat(ok, o, oa.len() as int);
            assert(in_t_star(a, s, o));
        }
    }
}

proof fn lemma_lw_star(a: Traced<RefT>, la: Lang, ok: spec_fn(Seq<u32>) -> bool)
    requires
        lw(la, a, ok),
    ensures
        lw(star(la), t_star(a), ok),
{
    assert forall|s: Seq<u32>| #![trigger star(la)(s)] star(la)(s) <==> exists|o: Seq<RefT>| #[trigger] t_star(a)(s, o) && pok(ok, o) by {
        lemma_lw_in_star(a, la, ok, s);
        if star(la)(s) {
            let o = choose|o: Seq<RefT>| #[trigger] in_t_star(a, s, o) && pok(ok, o);
            assert(t_star(a)(s, o));
        }
        if exists|o: Seq<RefT>| #[trigger] t_star(a)(s, o) && pok(ok, o) {
            let o = choose|o: Seq<RefT>| #[trigger] t_star(a)(s, o) && pok(ok, o);
            assert(in_t_star(a, s, o));
        }
    }
}

/// An [68] `EntityRef` with its name in `ok` is one whose name (`ref_name`) is in `ok`.
proof fn lemma_entity_ref_in(ok: spec_fn(Seq<u32>) -> bool, s: Seq<u32>)
    ensures
        entity_ref_in(ok)(s) <==> p_entity_ref()(s) && ok(ref_name(s)),
{
    reveal_strlit("&");
    reveal_strlit(";");
    let amp = lit(str("&"));
    let semi = lit(str(";"));
    let nok = |n: Seq<u32>| p_name_grammar()(n) && ok(n);
    if entity_ref_in(ok)(s) {
        let i = choose|i: int| 0 <= i <= s.len() && amp(s.subrange(0, i)) && cat(nok, semi)(s.subrange(i, s.len() as int));
        let r = s.subrange(i, s.len() as int);
        let k = choose|k: int| 0 <= k <= r.len() && nok(r.subrange(0, k)) && semi(r.subrange(k, r.len() as int));
        assert(nok(r.subrange(0, k)));
        assert(s.subrange(0, i) == str("&"));
        assert(str("&").len() == 1);
        assert(i == 1);
        assert(r.subrange(k, r.len() as int) == str(";"));
        assert(str(";").len() == 1);
        assert(k == r.len() - 1);
        assert(r.subrange(0, k) =~= ref_name(s));
        assert(cat(p_name_grammar(), semi)(r));
        assert(p_entity_ref()(s));
    }
    if p_entity_ref()(s) && ok(ref_name(s)) {
        let i = choose|i: int| 0 <= i <= s.len() && amp(s.subrange(0, i)) && cat(p_name_grammar(), semi)(s.subrange(i, s.len() as int));
        let r = s.subrange(i, s.len() as int);
        let k = choose|k: int| 0 <= k <= r.len() && p_name_grammar()(r.subrange(0, k)) && semi(r.subrange(k, r.len() as int));
        assert(s.subrange(0, i) == str("&"));
        assert(str("&").len() == 1);
        assert(i == 1);
        assert(r.subrange(k, r.len() as int) == str(";"));
        assert(str(";").len() == 1);
        assert(k == r.len() - 1);
        assert(r.subrange(0, k) =~= ref_name(s));
        assert(nok(r.subrange(0, k)));
        assert(cat(nok, semi)(r));
    }
}

/// [67] `Reference`, with entity names in `ok`, against the traced reference.
proof fn lemma_lw_reference(ok: spec_fn(Seq<u32>) -> bool, in_att: bool)
    ensures
        lw(reference_in(ok), reference_t(np(), name_leaf(in_att)), ok),
{
    assert forall|s: Seq<u32>| #![trigger entity_ref_in(ok)(s)] entity_ref_in(ok)(s) <==> exists|o: Seq<RefT>| #[trigger] name_leaf(in_att)(
        s,
        o,
    ) && pok(ok, o) by {
        lemma_entity_ref_in(ok, s);
        let o = seq![(in_att, ref_name(s))];
        if entity_ref_in(ok)(s) {
            assert(o[0] == (in_att, ref_name(s)));
            assert(name_leaf(in_att)(s, o) && pok(ok, o));
        }
        if exists|o2: Seq<RefT>| #[trigger] name_leaf(in_att)(s, o2) && pok(ok, o2) {
            let o2 = choose|o2: Seq<RefT>| #[trigger] name_leaf(in_att)(s, o2) && pok(ok, o2);
            assert(o2[0].1 == ref_name(s));
        }
    }
    lemma_lw_lang(p_char_ref(), ok);
    lemma_lw_alt(name_leaf(in_att), t_lang(p_char_ref(), np()), entity_ref_in(ok), p_char_ref(), ok);
}

/// [10] `AttValue`, [40] `STag` and [44] `EmptyElemTag`, with entity names in `ok`.
proof fn lemma_lw_tags(ok: spec_fn(Seq<u32>) -> bool)
    ensures
        lw(att_value_in(ok), att_value_t(np(), np(), name_leaf(true)), ok),
        lw(stag_in(ok), stag_t(np(), np(), name_leaf(true)), ok),
        lw(empty_elem_tag_in(ok), empty_elem_tag_t(np(), np(), name_leaf(true)), ok),
{
    let ea = name_leaf(true);
    let rf = reference_t(np(), ea);
    let lr = reference_in(ok);
    lemma_lw_reference(ok, true);
    let cd = class(att_value_char_dquote());
    let cs = class(att_value_char_squote());
    lemma_lw_lang(cd, ok);
    lemma_lw_lang(cs, ok);
    lemma_lw_alt(t_lang(cd, np()), rf, cd, lr, ok);
    lemma_lw_alt(t_lang(cs, np()), rf, cs, lr, ok);
    lemma_lw_star(t_alt(t_lang(cd, np()), rf), alt(cd, lr), ok);
    lemma_lw_star(t_alt(t_lang(cs, np()), rf), alt(cs, lr), ok);
    let dq = lit(str("\""));
    let sq = lit(str("'"));
    lemma_lw_lang(dq, ok);
    lemma_lw_lang(sq, ok);
    let dstar = t_star(t_alt(t_lang(cd, np()), rf));
    let sstar = t_star(t_alt(t_lang(cs, np()), rf));
    lemma_lw_cat(dstar, t_lang(dq, np()), star(alt(cd, lr)), dq, ok);
    lemma_lw_cat(sstar, t_lang(sq, np()), star(alt(cs, lr)), sq, ok);
    lemma_lw_cat(t_lang(dq, np()), t_cat(dstar, t_lang(dq, np())), dq, cat(star(alt(cd, lr)), dq), ok);
    lemma_lw_cat(t_lang(sq, np()), t_cat(sstar, t_lang(sq, np())), sq, cat(star(alt(cs, lr)), sq), ok);
    lemma_lw_alt(
        t_cat(t_lang(dq, np()), t_cat(dstar, t_lang(dq, np()))),
        t_cat(t_lang(sq, np()), t_cat(sstar, t_lang(sq, np()))),
        cat(dq, cat(star(alt(cd, lr)), dq)),
        cat(sq, cat(star(alt(cs, lr)), sq)),
        ok,
    );
    let av = att_value_t(np(), np(), ea);
    assert(lw(att_value_in(ok), av, ok));
    lemma_lw_lang(p_name_grammar(), ok);
    lemma_lw_lang(p_eq(), ok);
    lemma_lw_cat(t_lang(p_eq(), np()), av, p_eq(), att_value_in(ok), ok);
    lemma_lw_cat(t_lang(p_name_grammar(), np()), t_cat(t_lang(p_eq(), np()), av), p_name_grammar(), cat(p_eq(), att_value_in(ok)), ok);
    let at = attribute_t(np(), np(), ea);
    assert(lw(attribute_in(ok), at, ok));
    lemma_lw_lang(p_s(), ok);
    lemma_lw_cat(t_lang(p_s(), np()), at, p_s(), attribute_in(ok), ok);
    lemma_lw_star(t_cat(t_lang(p_s(), np()), at), cat(p_s(), attribute_in(ok)), ok);
    lemma_lw_opt(t_lang(p_s(), np()), p_s(), ok);
    let atts = t_star(t_cat(t_lang(p_s(), np()), at));
    let latts = star(cat(p_s(), attribute_in(ok)));
    let os = t_opt(t_lang(p_s(), np()));
    let gt = lit(str(">"));
    let sgt = lit(str("/>"));
    let lt = lit(str("<"));
    lemma_lw_lang(gt, ok);
    lemma_lw_lang(sgt, ok);
    lemma_lw_lang(lt, ok);
    lemma_lw_cat(os, t_lang(gt, np()), opt(p_s()), gt, ok);
    lemma_lw_cat(os, t_lang(sgt, np()), opt(p_s()), sgt, ok);
    lemma_lw_cat(atts, t_cat(os, t_lang(gt, np())), latts, cat(opt(p_s()), gt), ok);
    lemma_lw_cat(atts, t_cat(os, t_lang(sgt, np())), latts, cat(opt(p_s()), sgt), ok);
    lemma_lw_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(atts, t_cat(os, t_lang(gt, np()))),
        p_name_grammar(),
        cat(latts, cat(opt(p_s()), gt)),
        ok,
    );
    lemma_lw_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(atts, t_cat(os, t_lang(sgt, np()))),
        p_name_grammar(),
        cat(latts, cat(opt(p_s()), sgt)),
        ok,
    );
    lemma_lw_cat(
        t_lang(lt, np()),
        t_cat(t_lang(p_name_grammar(), np()), t_cat(atts, t_cat(os, t_lang(gt, np())))),
        lt,
        cat(p_name_grammar(), cat(latts, cat(opt(p_s()), gt))),
        ok,
    );
    lemma_lw_cat(
        t_lang(lt, np()),
        t_cat(t_lang(p_name_grammar(), np()), t_cat(atts, t_cat(os, t_lang(sgt, np())))),
        lt,
        cat(p_name_grammar(), cat(latts, cat(opt(p_s()), sgt))),
        ok,
    );
}

/// [43] `content`, with entity names in `ok` and the inner elements `el`.
proof fn lemma_lw_content_with(ok: spec_fn(Seq<u32>) -> bool, et: Traced<RefT>, el: Lang)
    requires
        lw(el, et, ok),
    ensures
        lw(content_in_with(ok, el), content_t_with(np(), np(), name_leaf(false), et), ok),
{
    let rf = reference_t(np(), name_leaf(false));
    let lr = reference_in(ok);
    lemma_lw_reference(ok, false);
    lemma_lw_lang(p_char_data(), ok);
    lemma_lw_opt(t_lang(p_char_data(), np()), p_char_data(), ok);
    lemma_lw_lang(p_cd_sect(), ok);
    lemma_lw_lang(p_pi(), ok);
    lemma_lw_lang(p_comment(), ok);
    lemma_lw_alt(t_lang(p_pi(), np()), t_lang(p_comment(), np()), p_pi(), p_comment(), ok);
    lemma_lw_alt(t_lang(p_cd_sect(), np()), t_alt(t_lang(p_pi(), np()), t_lang(p_comment(), np())), p_cd_sect(), alt(p_pi(), p_comment()), ok);
    let rest = t_alt(t_lang(p_cd_sect(), np()), t_alt(t_lang(p_pi(), np()), t_lang(p_comment(), np())));
    let lrest = alt(p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_lw_alt(rf, rest, lr, lrest, ok);
    lemma_lw_alt(et, t_alt(rf, rest), el, alt(lr, lrest), ok);
    let cd = t_opt(t_lang(p_char_data(), np()));
    let lcd = opt(p_char_data());
    let item = t_alt(et, t_alt(rf, rest));
    let litem = alt(el, alt(lr, lrest));
    lemma_lw_cat(item, cd, litem, lcd, ok);
    lemma_lw_star(t_cat(item, cd), cat(litem, lcd), ok);
    lemma_lw_cat(cd, t_star(t_cat(item, cd)), lcd, star(cat(litem, lcd)), ok);
}

/// The references of an element, as `expansion::element_refs` traces them, at depth `d`.
pub open spec fn refs_at(d: nat) -> Traced<RefT> {
    element_t_at(np(), np(), name_leaf(false), name_leaf(true), d)
}

/// [39] `element`, with entity names in `ok`, at depth `d`.
proof fn lemma_lw_element_at(ok: spec_fn(Seq<u32>) -> bool, d: nat)
    ensures
        lw(element_in_at(ok, d), refs_at(d), ok),
    decreases d,
{
    if d == 0 {
        assert forall|s: Seq<u32>| #![trigger element_in_at(ok, 0)(s)] element_in_at(ok, 0)(s) <==> exists|o: Seq<RefT>| #[trigger] refs_at(0)(
            s,
            o,
        ) && pok(ok, o) by {}
    } else {
        let dm = (d - 1) as nat;
        let inner = refs_at(dm);
        let ea = name_leaf(true);
        lemma_lw_element_at(ok, dm);
        lemma_lw_content_with(ok, inner, element_in_at(ok, dm));
        lemma_lw_tags(ok);
        lemma_lw_lang(p_etag(), ok);
        let ct = content_t_with(np(), np(), name_leaf(false), inner);
        let lc = content_in_with(ok, element_in_at(ok, dm));
        lemma_lw_cat(ct, t_lang(p_etag(), np()), lc, p_etag(), ok);
        lemma_lw_cat(stag_t(np(), np(), ea), t_cat(ct, t_lang(p_etag(), np())), stag_in(ok), cat(lc, p_etag()), ok);
        lemma_lw_alt(
            empty_elem_tag_t(np(), np(), ea),
            t_cat(stag_t(np(), np(), ea), t_cat(ct, t_lang(p_etag(), np()))),
            empty_elem_tag_in(ok),
            cat(stag_in(ok), cat(lc, p_etag())),
            ok,
        );
        assert(refs_at(d) == element_t_with(np(), np(), name_leaf(false), ea, inner));
        assert(element_in_at(ok, d) == element_in_with(ok, element_in_at(ok, dm)));
    }
}

/// **An element's entity references all name an entity in `ok`** (`entities::element_in(ok)`)
/// **exactly when every name in its references `ns` is in `ok`.**
pub proof fn lemma_element_in_refs(ok: spec_fn(Seq<u32>) -> bool, s: Seq<u32>, ns: Seq<RefT>)
    requires
        element_refs()(s, ns),
    ensures
        element_in(ok)(s) <==> pok(ok, ns),
{
    let d0 = choose|d: nat| #[trigger] element_t_at(nothing(), nothing(), name_leaf(false), name_leaf(true), d)(s, ns);
    assert(refs_at(d0)(s, ns));
    if element_in(ok)(s) {
        let d = choose|d: nat| #[trigger] element_in_at(ok, d)(s);
        lemma_lw_element_at(ok, d);
        let o = choose|o: Seq<RefT>| #[trigger] refs_at(d)(s, o) && pok(ok, o);
        assert(element_refs()(s, o));
        crate::docroots::lemma_element_refs_unique(s, ns, o);
    }
    if pok(ok, ns) {
        lemma_lw_element_at(ok, d0);
        assert(element_in_at(ok, d0)(s));
    }
}

/// A string of lowercase ASCII letters.
pub open spec fn lower(s: Seq<u32>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> 0x61 <= #[trigger] s[k] && s[k] <= 0x7A
}

proof fn lemma_lower_star(s: Seq<u32>)
    requires
        lower(s),
    ensures
        in_star(class(pruvo_xml_spec::names::name_char()), s),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.subrange(1, s.len() as int);
        assert forall|k: int| 0 <= k < r.len() implies 0x61 <= #[trigger] r[k] && r[k] <= 0x7A by {
            assert(r[k] == s[k + 1]);
        }
        lemma_lower_star(r);
        assert(s.subrange(0, 1).len() == 1 && s.subrange(0, 1)[0] == s[0]);
        assert(class(pruvo_xml_spec::names::name_char())(s.subrange(0, 1)));
    }
}

/// **A non-empty string of lowercase ASCII letters is an NS [4] `NCName`.**
pub proof fn lemma_lower_nc_name(s: Seq<u32>)
    requires
        s.len() > 0,
        lower(s),
    ensures
        pruvo_xml_spec::namespaces::ns_p_nc_name()(s),
{
    reveal_strlit(":");
    let r = s.subrange(1, s.len() as int);
    assert forall|k: int| 0 <= k < r.len() implies 0x61 <= #[trigger] r[k] && r[k] <= 0x7A by {
        assert(r[k] == s[k + 1]);
    }
    lemma_lower_star(r);
    assert(s.subrange(0, 1).len() == 1 && s.subrange(0, 1)[0] == s[0]);
    assert(class(pruvo_xml_spec::names::name_start_char())(s.subrange(0, 1)));
    assert(p_name_grammar()(s));
    let anyc = star(class(pruvo_xml_spec::cdata::any_char()));
    let colon = cat(lit(str(":")), anyc);
    if cat(anyc, colon)(s) {
        let i = choose|i: int| 0 <= i <= s.len() && anyc(s.subrange(0, i)) && colon(s.subrange(i, s.len() as int));
        let u = s.subrange(i, s.len() as int);
        let k = choose|k: int| 0 <= k <= u.len() && lit(str(":"))(u.subrange(0, k)) && anyc(u.subrange(k, u.len() as int));
        assert(u.subrange(0, k) == str(":"));
        assert(str(":").len() == 1 && str(":")[0] == 0x3A);
        assert(u[0] == u.subrange(0, k)[0]);
        assert(u[0] == s[i]);
    }
}

/// **The five predefined entities' names are NCNames.**
pub proof fn lemma_predefined_nc_name(n: Seq<u32>)
    requires
        pruvo_xml_spec::entities::predefined_entity(n),
    ensures
        pruvo_xml_spec::namespaces::ns_p_nc_name()(n),
{
    reveal_strlit("amp");
    reveal_strlit("lt");
    reveal_strlit("gt");
    reveal_strlit("apos");
    reveal_strlit("quot");
    lemma_lower_nc_name(n);
}

} // verus!
