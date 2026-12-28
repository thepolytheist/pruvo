//! The names of the attributes with defaults are `QName`s once the DTD's are (decision 0018, step
//! 6). `treenames::tag_qnames` asks that the attributes a tag receives by default have `QName`s;
//! `nsnames::dtd_qnames` already asks it of every attribute name in the DTD as read. This file
//! connects the two: the binding definition of a default (`defaults::att_default_of`) is an
//! `AttDef` of an `AttlistDecl` of the DTD as read, and in an `AttlistDecl` whose attribute names
//! are `QName`s (`nsnames::attlist_decl_n`), every `AttDef` has a `QName` (`lemma_default_qname`).
//!
//! The proof reads an `AttlistDecl` as a traced grammar whose trace is its attribute names
//! (`al_t`), with `Name`s or with `QName`s; by `interp::treetags::tu2`, any two traces of one
//! string are equal (`lemma_al_u2`).

#[cfg(verus_only)]
use crate::attlist::{s_default, type_default};
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::{p_att_def, p_att_type, p_attlist_decl, p_default_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::whole;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::nothing;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::tl;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::tagsuniq::{eq2, lemma_rcat_eq2};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treetags::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::*;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, name_start_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::ns_p_qname;
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use vstd::prelude::*;

verus! {

/// What follows an attribute's name in an `AttDef`: `S AttType S DefaultDecl`.
pub open spec fn rest_l() -> Lang {
    cat(p_s(), type_default())
}

/// `S? '>'`.
pub open spec fn close_l() -> Lang {
    cat(opt(p_s()), lit(str(">")))
}

/// [53] `AttDef` with its name in `q`, traced with its name.
pub open spec fn ad_t(q: Lang) -> Traced<Seq<u32>> {
    t_cat(t_lang(p_s(), nothing()), t_cat(t_lang(q, whole()), t_lang(rest_l(), nothing())))
}

/// [52] `AttlistDecl` with its names in `q`, traced with its attribute names.
pub open spec fn al_t(q: Lang) -> Traced<Seq<u32>> {
    t_cat(
        t_lang(cat(lit(str("<!ATTLIST")), p_s()), nothing()),
        t_cat(t_lang(q, nothing()), t_cat(t_star(ad_t(q)), t_lang(close_l(), nothing()))),
    )
}

/// `AttDef` as its parts.
pub proof fn lemma_att_def_parts()
    ensures
        p_att_def() == cat(p_s(), cat(p_name_grammar(), rest_l())),
        rest_l() == cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))),
{
}

/// A leaf of `Name`s against one of a part of them.
pub proof fn lemma_leaf_sub(l1: Lang, l2: Lang, e: spec_fn(Seq<u32>) -> Seq<Seq<u32>>, f: Lang)
    requires
        det(l1, f),
        forall|s: Seq<u32>| #[trigger] l2(s) ==> l1(s),
    ensures
        tu2(t_lang(l1, e), t_lang(l2, e), f, eq2()),
        tl(t_lang(l1, e), l1),
        tl(t_lang(l2, e), l1),
{
    reveal(det2);
    assert(det2(l1, l2, f));
    assert(tl(t_lang(l2, e), l2));
    lemma_u2_leaf(t_lang(l1, e), t_lang(l2, e), l1, l2, f, eq2());
}

/// `S AttType S DefaultDecl` ends at one place before what follows an `AttDef`.
proof fn lemma_rest_det(k: Lang)
    requires
        firsts(k, sp_gt_c()),
    ensures
        det(rest_l(), k),
        firsts(rest_l(), space()),
{
    lemma_runs();
    lemma_firsts_basic();
    let dd = p_default_decl();
    lemma_default_decl_det(k);
    lemma_det_cat_run(p_s(), dd, k, space(), hashq_c());
    lemma_firsts_cat(p_s(), dd, space());
    lemma_firsts_cat(cat(p_s(), dd), k, space());
    lemma_att_type_det(cat(cat(p_s(), dd), k));
    lemma_det_cat(p_att_type(), cat(p_s(), dd), k);
    lemma_firsts_cat(p_att_type(), cat(p_s(), dd), att_c());
    lemma_det_cat_run(p_s(), cat(p_att_type(), cat(p_s(), dd)), k, space(), att_c());
    lemma_firsts_cat(p_s(), cat(p_att_type(), cat(p_s(), dd)), space());
    lemma_att_def_parts();
}

/// `QName`s are `Name`s.
proof fn lemma_q_sub(q: Lang)
    requires
        q == p_name_grammar() || q == ns_p_qname(),
    ensures
        forall|s: Seq<u32>| #[trigger] q(s) ==> p_name_grammar()(s),
{
    crate::nsname::lemma_name_subs();
}

/// The `AttDef`s of the two grammars, before `k`.
proof fn lemma_ad_u2(q: Lang, k: Lang)
    requires
        q == ns_p_qname(),
        firsts(k, sp_gt_c()),
    ensures
        tu2(ad_t(p_name_grammar()), ad_t(q), k, eq2()),
        tl(ad_t(p_name_grammar()), p_att_def()),
        tl(ad_t(q), p_att_def()),
{
    let nn = p_name_grammar();
    let r = eq2();
    lemma_rcat_eq2();
    lemma_q_sub(q);
    lemma_rest_det(k);
    lemma_runs();
    lemma_firsts_basic();
    let rt = t_lang(rest_l(), nothing::<Seq<u32>>());
    lemma_leaf_sub(rest_l(), rest_l(), nothing(), k);
    // The name, before the rest.
    assert(forall|x: u32| #[trigger] space()(x) ==> !name_char()(x)) by {
        crate::decls::lemma_name_class();
    }
    lemma_det_run(nn, nn, name_char(), cat(rest_l(), k));
    lemma_firsts_cat(rest_l(), k, space());
    lemma_leaf_sub(nn, q, whole(), cat(rest_l(), k));
    lemma_u2_cat(t_lang(nn, whole()), rt, t_lang(q, whole()), rt, nn, rest_l(), k, r);
    lemma_tl_cat(t_lang(nn, whole()), rt, nn, rest_l());
    lemma_tl_cat(t_lang(q, whole()), rt, nn, rest_l());
    // The white space, before the name.
    let g = cat(cat(nn, rest_l()), k);
    lemma_firsts_cat(nn, rest_l(), name_start_char());
    lemma_firsts_cat(cat(nn, rest_l()), k, name_start_char());
    assert(forall|x: u32| #[trigger] name_start_char()(x) ==> !space()(x)) by {}
    lemma_det_run(p_s(), p_s(), space(), g);
    lemma_leaf_sub(p_s(), p_s(), nothing(), g);
    lemma_u2_cat(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(nn, whole()), rt),
        t_lang(p_s(), nothing()),
        t_cat(t_lang(q, whole()), rt),
        p_s(),
        cat(nn, rest_l()),
        k,
        r,
    );
    lemma_tl_cat(t_lang(p_s(), nothing()), t_cat(t_lang(nn, whole()), rt), p_s(), cat(nn, rest_l()));
    lemma_tl_cat(t_lang(p_s(), nothing()), t_cat(t_lang(q, whole()), rt), p_s(), cat(nn, rest_l()));
    lemma_att_def_parts();
}

/// **Two traces of an `AttlistDecl`, with `Name`s and with `QName`s, are equal.**
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_al_u2(q: Lang)
    requires
        q == ns_p_qname(),
    ensures
        tu2(al_t(p_name_grammar()), al_t(q), anything(), eq2()),
{
    let nn = p_name_grammar();
    let r = eq2();
    let f = anything();
    let ad = p_att_def();
    lemma_rcat_eq2();
    lemma_q_sub(q);
    lemma_runs();
    lemma_firsts_basic();
    // The close.
    lemma_close_det(f);
    let ct = t_lang(close_l(), nothing::<Seq<u32>>());
    lemma_leaf_sub(close_l(), close_l(), nothing(), f);
    // The definitions.
    let g = cat(close_l(), f);
    let k = cat(star(ad), g);
    lemma_att_def_det(g);
    lemma_firsts_star_cat(ad, g, space(), sp_gt_c(), sp_gt_c());
    lemma_att_def_det(k);
    lemma_ad_u2(q, k);
    lemma_excl_ws(ad, g, name_start_char(), gt_c());
    lemma_u2_star(ad_t(nn), ad_t(q), ad, g, r);
    lemma_tl_star(ad_t(nn), ad);
    lemma_tl_star(ad_t(q), ad);
    lemma_u2_cat(t_star(ad_t(nn)), ct, t_star(ad_t(q)), ct, star(ad), close_l(), f, r);
    lemma_tl_cat(t_star(ad_t(nn)), ct, star(ad), close_l());
    lemma_tl_cat(t_star(ad_t(q)), ct, star(ad), close_l());
    // The element type's name.
    let h = cat(cat(star(ad), close_l()), f);
    assert(forall|x: u32| #[trigger] sp_gt_c()(x) ==> !name_char()(x)) by {
        reveal(pruvo_xml_spec::names::p_name_char);
    }
    lemma_firsts_star_cat(ad, close_l(), space(), sp_gt_c(), sp_gt_c());
    lemma_firsts_cat(cat(star(ad), close_l()), f, sp_gt_c());
    lemma_det_run(nn, nn, name_char(), h);
    lemma_leaf_sub(nn, q, nothing(), h);
    let rest1 = t_cat(t_star(ad_t(nn)), ct);
    let rest2 = t_cat(t_star(ad_t(q)), ct);
    lemma_u2_cat(t_lang(nn, nothing()), rest1, t_lang(q, nothing()), rest2, nn, cat(star(ad), close_l()), f, r);
    lemma_tl_cat(t_lang(nn, nothing()), rest1, nn, cat(star(ad), close_l()));
    lemma_tl_cat(t_lang(q, nothing()), rest2, nn, cat(star(ad), close_l()));
    // `<!ATTLIST S`.
    let hd = cat(lit(str("<!ATTLIST")), p_s());
    let h2 = cat(cat(nn, cat(star(ad), close_l())), f);
    lemma_firsts_cat(nn, cat(star(ad), close_l()), name_start_char());
    lemma_firsts_cat(cat(nn, cat(star(ad), close_l())), f, name_start_char());
    assert(forall|x: u32| #[trigger] name_start_char()(x) ==> !space()(x)) by {}
    lemma_det_run(p_s(), p_s(), space(), h2);
    lemma_det_cat_lit(str("<!ATTLIST"), p_s(), h2);
    lemma_leaf_sub(hd, hd, nothing(), h2);
    lemma_u2_cat(
        t_lang(hd, nothing()),
        t_cat(t_lang(nn, nothing()), rest1),
        t_lang(hd, nothing()),
        t_cat(t_lang(q, nothing()), rest2),
        hd,
        cat(nn, cat(star(ad), close_l())),
        f,
        r,
    );
}

// --- Traces from the strings ----------------------------------------------------------------------------

/// Every item of `o` is in `q`.
pub open spec fn all_in(q: Lang, o: Seq<Seq<u32>>) -> bool {
    forall|z: int| 0 <= z < o.len() ==> q(#[trigger] o[z])
}

proof fn lemma_all_in_cat(q: Lang, a: Seq<Seq<u32>>, b: Seq<Seq<u32>>)
    requires
        all_in(q, a),
        all_in(q, b),
    ensures
        all_in(q, a + b),
{
    assert forall|z: int| 0 <= z < (a + b).len() implies q(#[trigger] (a + b)[z]) by {
        if z < a.len() {
            assert((a + b)[z] == a[z]);
        } else {
            assert((a + b)[z] == b[z - a.len()]);
        }
    }
}

/// An `AttDef` with its name in `q` has a trace: its name.
pub proof fn lemma_ad_ex(q: Lang, w: Seq<u32>) -> (nm: Seq<u32>)
    requires
        cat(p_s(), cat(q, rest_l()))(w),
    ensures
        ad_t(q)(w, seq![nm]),
        q(nm),
{
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let i = pruvo_xml_spec::interp::entities::lemma_mid(p_s(), cat(q, rest_l()), w, 0, n);
    let j = pruvo_xml_spec::interp::entities::lemma_mid(q, rest_l(), w, i, n);
    let nm = w.subrange(i, j);
    let none = Seq::<Seq<u32>>::empty();
    assert(t_lang(q, whole())(nm, seq![nm]));
    assert(nothing::<Seq<u32>>()(w.subrange(j, n)) =~= none);
    crate::nametrace::lemma_cat_in(t_lang(q, whole()), t_lang(rest_l(), nothing()), nm, seq![nm], w.subrange(j, n), none);
    assert(nm + w.subrange(j, n) =~= w.subrange(i, n));
    assert(seq![nm] + none =~= seq![nm]);
    assert(nothing::<Seq<u32>>()(w.subrange(0, i)) =~= none);
    crate::nametrace::lemma_cat_in(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(q, whole()), t_lang(rest_l(), nothing())),
        w.subrange(0, i),
        none,
        w.subrange(i, n),
        seq![nm],
    );
    assert(w.subrange(0, i) + w.subrange(i, n) =~= w);
    assert(none + seq![nm] =~= seq![nm]);
    nm
}

/// An `AttDef` for `a` has the trace `a`.
pub proof fn lemma_ad_lit(a: Seq<u32>, w: Seq<u32>)
    requires
        p_name_grammar()(a),
        cat(p_s(), cat(lit(a), rest_l()))(w),
    ensures
        ad_t(p_name_grammar())(w, seq![a]),
{
    let q = p_name_grammar();
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let i = pruvo_xml_spec::interp::entities::lemma_mid(p_s(), cat(lit(a), rest_l()), w, 0, n);
    let j = pruvo_xml_spec::interp::entities::lemma_mid(lit(a), rest_l(), w, i, n);
    let nm = w.subrange(i, j);
    assert(nm == a);
    let none = Seq::<Seq<u32>>::empty();
    assert(t_lang(q, whole())(nm, seq![nm]));
    assert(nothing::<Seq<u32>>()(w.subrange(j, n)) =~= none);
    crate::nametrace::lemma_cat_in(t_lang(q, whole()), t_lang(rest_l(), nothing()), nm, seq![nm], w.subrange(j, n), none);
    assert(nm + w.subrange(j, n) =~= w.subrange(i, n));
    assert(seq![nm] + none =~= seq![nm]);
    assert(nothing::<Seq<u32>>()(w.subrange(0, i)) =~= none);
    crate::nametrace::lemma_cat_in(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(q, whole()), t_lang(rest_l(), nothing())),
        w.subrange(0, i),
        none,
        w.subrange(i, n),
        seq![nm],
    );
    assert(w.subrange(0, i) + w.subrange(i, n) =~= w);
    assert(none + seq![nm] =~= seq![nm]);
}

/// `AttDef*` with names in `q` has a trace, with all its names in `q`.
pub proof fn lemma_ads_ex(q: Lang, w: Seq<u32>) -> (o: Seq<Seq<u32>>)
    requires
        star(cat(p_s(), cat(q, rest_l())))(w),
    ensures
        in_t_star(ad_t(q), w, o),
        all_in(q, o),
    decreases w.len(),
{
    let a = cat(p_s(), cat(q, rest_l()));
    if w.len() == 0 {
        Seq::empty()
    } else {
        let i = choose|i: int| 1 <= i <= w.len() && #[trigger] a(w.subrange(0, i)) && in_star(a, w.subrange(i, w.len() as int));
        let nm = lemma_ad_ex(q, w.subrange(0, i));
        let o2 = lemma_ads_ex(q, w.subrange(i, w.len() as int));
        crate::nametrace::lemma_star_in(ad_t(q), w.subrange(0, i), seq![nm], w.subrange(i, w.len() as int), o2);
        assert(w.subrange(0, i) + w.subrange(i, w.len() as int) =~= w);
        assert(all_in(q, seq![nm])) by {
            assert(seq![nm][0] == nm);
        }
        lemma_all_in_cat(q, seq![nm], o2);
        seq![nm] + o2
    }
}

/// Two traces of `A*` side by side.
pub proof fn lemma_star_cat(tr: Traced<Seq<u32>>, s1: Seq<u32>, o1: Seq<Seq<u32>>, s2: Seq<u32>, o2: Seq<Seq<u32>>)
    requires
        in_t_star(tr, s1, o1),
        in_t_star(tr, s2, o2),
    ensures
        in_t_star(tr, s1 + s2, o1 + o2),
    decreases s1.len(),
{
    if s1.len() == 0 {
        assert(s1 + s2 =~= s2);
        assert(o1 + o2 =~= o2);
    } else {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s1.len() && 0 <= j <= o1.len() && #[trigger] tr(s1.subrange(0, i), o1.subrange(0, j)) && in_t_star(
                tr,
                s1.subrange(i, s1.len() as int),
                o1.subrange(j, o1.len() as int),
            );
        lemma_star_cat(tr, s1.subrange(i, s1.len() as int), o1.subrange(j, o1.len() as int), s2, o2);
        crate::nametrace::lemma_star_in(
            tr,
            s1.subrange(0, i),
            o1.subrange(0, j),
            s1.subrange(i, s1.len() as int) + s2,
            o1.subrange(j, o1.len() as int) + o2,
        );
        assert(s1.subrange(0, i) + (s1.subrange(i, s1.len() as int) + s2) =~= s1 + s2);
        assert(o1.subrange(0, j) + (o1.subrange(j, o1.len() as int) + o2) =~= o1 + o2);
    }
}

/// An `AttlistDecl` from its head, its definitions with their trace, and its close.
proof fn lemma_al_in(q: Lang, e: Lang, h: Seq<u32>, nme: Seq<u32>, w: Seq<u32>, o: Seq<Seq<u32>>, c: Seq<u32>)
    requires
        cat(lit(str("<!ATTLIST")), p_s())(h),
        q(nme),
        in_t_star(ad_t(q), w, o),
        close_l()(c),
    ensures
        al_t(q)(h + nme + w + c, o),
{
    let none = Seq::<Seq<u32>>::empty();
    assert(nothing::<Seq<u32>>()(c) =~= none);
    crate::nametrace::lemma_cat_in(t_star(ad_t(q)), t_lang(close_l(), nothing()), w, o, c, none);
    assert(o + none =~= o);
    assert(nothing::<Seq<u32>>()(nme) =~= none);
    crate::nametrace::lemma_cat_in(t_lang(q, nothing()), t_cat(t_star(ad_t(q)), t_lang(close_l(), nothing())), nme, none, w + c, o);
    assert(none + o =~= o);
    assert(nothing::<Seq<u32>>()(h) =~= none);
    crate::nametrace::lemma_cat_in(
        t_lang(cat(lit(str("<!ATTLIST")), p_s()), nothing()),
        t_cat(t_lang(q, nothing()), t_cat(t_star(ad_t(q)), t_lang(close_l(), nothing()))),
        h,
        none,
        nme + (w + c),
        o,
    );
    assert(h + (nme + (w + c)) =~= h + nme + w + c);
}

/// The trace of an `AttlistDecl` with `QName`s: all its names are `QName`s.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
proof fn lemma_q_trace(d: Seq<u32>) -> (o2: Seq<Seq<u32>>)
    requires
        pruvo_xml_spec::nsnames::attlist_decl_n(ns_p_qname(), p_name_grammar())(d),
    ensures
        al_t(ns_p_qname())(d, o2),
        all_in(ns_p_qname(), o2),
{
    use pruvo_xml_spec::interp::entities::lemma_mid;
    hide(al_t);
    hide(ad_t);
    let q = ns_p_qname();
    let nn = p_name_grammar();
    let len = d.len() as int;
    crate::nsatt::lemma_att_forms(true);
    assert(pruvo_xml_spec::interp::nsnames::qm(true) == q);
    assert(pruvo_xml_spec::interp::nsnames::ncm(true) == nn);
    assert(crate::nsatt::td_l(nn) == type_default());
    lemma_att_def_parts();
    let adq = cat(p_s(), cat(q, rest_l()));
    assert(pruvo_xml_spec::nsnames::att_def_n(q, nn) == adq);
    assert(d.subrange(0, len) =~= d);
    let i1 = lemma_mid(lit(str("<!ATTLIST")), cat(p_s(), cat(q, crate::seq::star_then(adq, crate::decls::close_gt_l()))), d, 0, len);
    let i2 = lemma_mid(p_s(), cat(q, crate::seq::star_then(adq, crate::decls::close_gt_l())), d, i1, len);
    let i3 = lemma_mid(q, crate::seq::star_then(adq, crate::decls::close_gt_l()), d, i2, len);
    let i4 = lemma_mid(star(adq), close_l(), d, i3, len);
    let o2 = lemma_ads_ex(q, d.subrange(i3, i4));
    crate::seq::lemma_cat_at(lit(str("<!ATTLIST")), p_s(), d, 0, i1, i2);
    lemma_al_in(q, q, d.subrange(0, i2), d.subrange(i2, i3), d.subrange(i3, i4), o2, d.subrange(i4, len));
    assert(d.subrange(0, i2) + d.subrange(i2, i3) + d.subrange(i3, i4) + d.subrange(i4, len) =~= d);
    o2
}

/// A trace of an `AttlistDecl` with `Name`s that holds the attribute with a default, `a`.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
proof fn lemma_n_trace(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>) -> (r: (Seq<Seq<u32>>, int))
    requires
        pruvo_xml_spec::defaults::attlist_default(d, n, a, v),
    ensures
        al_t(p_name_grammar())(d, r.0),
        0 <= r.1 < r.0.len(),
        r.0[r.1] == a,
{
    use pruvo_xml_spec::interp::entities::lemma_mid;
    use pruvo_xml_spec::normalize::att_def_for;
    hide(al_t);
    hide(ad_t);
    let nn = p_name_grammar();
    let len = d.len() as int;
    lemma_att_def_parts();
    let (p, e, t) = pruvo_xml_spec::interp::defaults::lemma_default_positions(d, n, a, v);
    let pre = d.subrange(0, p);
    let pl = pre.len() as int;
    assert(pre.subrange(0, pl) =~= pre);
    let ad0 = minus(p_att_def(), att_def_for(a));
    let j1 = lemma_mid(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(ad0))), pre, 0, pl);
    let j2 = lemma_mid(p_s(), cat(lit(n), star(ad0)), pre, j1, pl);
    let j3 = lemma_mid(lit(n), star(ad0), pre, j2, pl);
    crate::seq::lemma_cat_at(lit(str("<!ATTLIST")), p_s(), pre, 0, j1, j2);
    let w1 = pre.subrange(j3, pl);
    assert(crate::seq::sub_lang(ad0, p_att_def()));
    crate::seq::lemma_star_sub(ad0, p_att_def(), w1);
    let oa = lemma_ads_ex(nn, w1);
    let w2 = d.subrange(p, e);
    assert(att_def_for(a)(w2));
    lemma_ad_lit(a, w2);
    let tail = d.subrange(e, len);
    let tl2 = tail.len() as int;
    assert(tail.subrange(0, tl2) =~= tail);
    let m1 = lemma_mid(star(p_att_def()), close_l(), tail, 0, tl2);
    let ob = lemma_ads_ex(nn, tail.subrange(0, m1));
    crate::nametrace::lemma_star_in(ad_t(nn), w2, seq![a], tail.subrange(0, m1), ob);
    lemma_star_cat(ad_t(nn), w1, oa, w2 + tail.subrange(0, m1), seq![a] + ob);
    let o1 = oa + (seq![a] + ob);
    assert(pre.subrange(j2, j3) == n);
    lemma_al_in(nn, nn, pre.subrange(0, j2), pre.subrange(j2, j3), w1 + (w2 + tail.subrange(0, m1)), o1, tail.subrange(m1, tl2));
    assert(pre.subrange(0, j2) + pre.subrange(j2, j3) + (w1 + (w2 + tail.subrange(0, m1))) + tail.subrange(m1, tl2) =~= d);
    assert(o1[oa.len() as int] == a);
    (o1, oa.len() as int)
}

/// **An attribute with a default, in an `AttlistDecl` whose attribute names are `QName`s, has a
/// `QName`.**
pub proof fn lemma_default_qname(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>)
    requires
        pruvo_xml_spec::nsnames::attlist_decl_n(ns_p_qname(), p_name_grammar())(d),
        pruvo_xml_spec::defaults::attlist_default(d, n, a, v),
    ensures
        ns_p_qname()(a),
{
    let q = ns_p_qname();
    let len = d.len() as int;
    let o2 = lemma_q_trace(d);
    let (o1, z) = lemma_n_trace(d, n, a, v);
    lemma_al_u2(q);
    assert(d.subrange(0, len) =~= d);
    lemma_starts(anything(), d, len, len);
    lemma_u2(al_t(p_name_grammar()), al_t(q), anything(), eq2(), d, 0, len, len, o1, o2);
    assert(o2[z] == a);
}

// --- In the DTD as read ----------------------------------------------------------------------------------

/// From an aligned place `i`, the pieces of a run of declarations with `QName`s reach the
/// `AttlistDecl` that is the atom `p..e` as one of them, so it has `QName`s.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_n_walk(x: Seq<u32>, b: Seq<int>, k: int, i: int, kk: int)
    requires
        pruvo_xml_spec::interp::unique::atoms_ok(x, b),
        crate::gebinds::al(x, b, k, i),
        star(alt(pruvo_xml_spec::dtd::p_markupdecl(), p_s()))(x.subrange(0, i)),
        0 <= kk && kk + 1 < b.len(),
        i <= b[kk],
        p_attlist_decl()(x.subrange(b[kk], b[kk + 1])),
        in_star(
            alt(
                pruvo_xml_spec::nsnames::markupdecl_n(ns_p_qname(), p_name_grammar()),
                alt(pruvo_xml_spec::nsnames::pe_reference_n(p_name_grammar()), p_s()),
            ),
            x.subrange(i, x.len() as int),
        ),
    ensures
        pruvo_xml_spec::nsnames::attlist_decl_n(ns_p_qname(), p_name_grammar())(x.subrange(b[kk], b[kk + 1])),
    decreases b[kk] - i,
{
    use pruvo_xml_spec::dtd::p_markupdecl;
    use pruvo_xml_spec::nsnames::{markupdecl_n, pe_reference_n, attlist_decl_n};
    use pruvo_xml_spec::interp::unique::space_atom;
    hide(p_markupdecl);
    hide(p_s);
    let q = ns_p_qname();
    let nn = p_name_grammar();
    let p = b[kk];
    let e = b[kk + 1];
    let pc = alt(markupdecl_n(q, nn), alt(pe_reference_n(nn), p_s()));
    let ms = alt(p_markupdecl(), p_s());
    pruvo_xml_spec::interp::unique::lemma_atom(x, b, kk);
    pruvo_xml_spec::interp::unique::lemma_atom_bounds(x, b, kk + 1);
    pruvo_xml_spec::interp::unique::lemma_atom(x, b, k);
    pruvo_xml_spec::interp::unique::lemma_atom_bounds(x, b, k);
    let wa = x.subrange(p, e);
    pruvo_xml_spec::interp::unique::lemma_markupdecl_prefixes();
    reveal(p_markupdecl);
    assert(p_markupdecl()(wa));
    assert(wa[0] == x[p] && wa[1] == x[p + 1] && wa[2] == x[p + 2]);
    assert(x[p] == 0x3C);
    let u = x.subrange(i, x.len() as int);
    assert(u.len() > 0);
    let m = choose|m: int| 1 <= m <= u.len() && #[trigger] pc(u.subrange(0, m)) && in_star(pc, u.subrange(m, u.len() as int));
    let j = i + m;
    let w = x.subrange(i, j);
    assert(u.subrange(0, m) =~= w);
    assert(u.subrange(m, u.len() as int) =~= x.subrange(j, x.len() as int));
    assert(w[0] == x[i]);
    crate::nsdtd::lemma_md_sub(true);
    crate::nsdtd::lemma_wpe_sub();
    assert(pruvo_xml_spec::interp::nsnames::qm(true) == q && pruvo_xml_spec::interp::nsnames::ncm(true) == nn);
    if pe_reference_n(nn)(w) {
        crate::gebinds::lemma_no_peref(x, b, k, i, j);
    }
    if p_s()(w) {
        reveal(p_s);
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
        assert(j <= p) by {
            if j > p {
                assert(w[p - i] == x[p]);
            }
        }
    } else {
        assert(markupdecl_n(q, nn)(w));
        assert(p_markupdecl()(w));
        if i == p {
            pruvo_xml_spec::interp::unique::lemma_aligned(x, b, p, j);
            let kw = choose|kw: int| 0 <= kw && kw + 1 < b.len() && b[kw] == p && #[trigger] b[kw + 1] == j;
            if kw < kk {
                crate::atroots::lemma_b_mono(x, b, kw, kk);
            }
            if kk < kw {
                crate::atroots::lemma_b_mono(x, b, kk, kw);
            }
            assert(j == e);
            crate::nsdtd::lemma_md_prefixes(q, nn, w);
            assert(attlist_decl_n(q, nn)(w));
            return;
        }
        // A declaration from before `p` ends by `p`.
        pruvo_xml_spec::interp::unique::lemma_aligned(x, b, i, j);
        let kw = choose|kw: int| 0 <= kw && kw + 1 < b.len() && b[kw] == i && #[trigger] b[kw + 1] == j;
        assert(kw < kk) by {
            if kw >= kk {
                if kw > kk {
                    crate::atroots::lemma_b_mono(x, b, kk, kw);
                }
            }
        }
        if kw + 1 < kk {
            crate::atroots::lemma_b_mono(x, b, kw + 1, kk);
        }
    }
    assert(ms(w));
    crate::gebinds::lemma_star_one(ms, w);
    let k1 = pruvo_xml_spec::interp::unique::lemma_walk_to(x, b, k, i, j);
    assert(x.subrange(0, i) + w =~= x.subrange(0, j));
    pruvo_xml_spec::interp::ends::lemma_star_append(ms, x.subrange(0, i), w);
    lemma_n_walk(x, b, k1, j, kk);
}

/// An `AttlistDecl` of a run of declarations with `QName`s has `QName`s.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_att_at_n(o: Seq<u32>, p: int, e: int)
    requires
        pruvo_xml_spec::interp::dfltlegal::decls(o),
        crate::atroots::att_at(o, p, e),
        pruvo_xml_spec::nsnames::decls_n(ns_p_qname(), p_name_grammar())(o),
    ensures
        pruvo_xml_spec::nsnames::attlist_decl_n(ns_p_qname(), p_name_grammar())(o.subrange(p, e)),
{
    hide(pruvo_xml_spec::dtd::p_markupdecl);
    let b = pruvo_xml_spec::interp::dfltlegal::lemma_decls_atoms(o);
    reveal(pruvo_xml_spec::interp::dfltlegal::decls);
    crate::atroots::lemma_att_lt(o.subrange(p, e));
    pruvo_xml_spec::interp::unique::lemma_aligned(o, b, p, e);
    let kk = choose|kk: int| 0 <= kk && kk + 1 < b.len() && b[kk] == p && #[trigger] b[kk + 1] == e;
    pruvo_xml_spec::interp::unique::lemma_atom(o, b, 0);
    assert(o.subrange(0, 0) =~= Seq::<u32>::empty());
    assert(o.subrange(0, o.len() as int) =~= o);
    lemma_n_walk(o, b, 0, 0, kk);
}

/// **The attributes with defaults have `QName`s when the DTD as read has**: at a document whose
/// internal subset `x0` has its parameter-entity references where XML 1.0 allows them, when the
/// declarations of the DTD as read have `QName`s (as `nsnames::dtd_qnames` asks), every attribute
/// with a default value (`defaults::has_default`) has a `QName`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_defaults_qnames(t: Seq<u32>, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>)
    requires
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(x0),
        pruvo_xml_spec::nsnames::decls_n(ns_p_qname(), p_name_grammar())(pruvo_xml_spec::params::dtd_text(t, x0)),
        pruvo_xml_spec::defaults::has_default(pruvo_xml_spec::params::doc_standalone(t), x0, n, a),
    ensures
        ns_p_qname()(a),
{
    use pruvo_xml_spec::params::{dtd_read, dtd_roots};
    hide(pruvo_xml_spec::nsnames::decls_n);
    hide(pruvo_xml_spec::nsnames::attlist_decl_n);
    hide(pruvo_xml_spec::defaults::attlist_default);
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let (kd, v) = choose|k: int, v: Seq<u32>| #[trigger] pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k, v);
    let rs = dtd_roots(sa, x0);
    assert(dtd_read(sa, x0) is Ok);
    let o = dtd_read(sa, x0)->Ok_0;
    assert(pruvo_xml_spec::params::dtd_text(t, x0) == o);
    crate::atroots::lemma_dtd_roots_list(sa, x0);
    let r = rs[kd];
    let p = r.0.len() as int;
    let e = (r.0.len() + r.3.len()) as int;
    assert(crate::atroots::att_at(o, p, e));
    assert(r.3 == o.subrange(p, e));
    lemma_att_at_n(o, p, e);
    lemma_default_qname(r.3, n, a, v);
}

} // verus!
