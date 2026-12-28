//! The references in an attribute-list declaration's default values are all read in an attribute
//! value (`expansion::attlist_default_refs`): its trace emits only through `name_leaf(true)`. Each
//! traced combinator keeps that property (`all_att`), so a default value's root reaches only
//! nodes in an attribute value, and its No Recursion is a cycle search (decision 0020).

#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    att_def_t, att_value_t, attlist_decl_t, attlist_default_refs, default_decl_t, name_leaf,
    nothing, reference_t,
};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use vstd::prelude::*;

verus! {

/// Every trace of `tr` is of references in an attribute value.
pub open spec fn all_att(tr: Traced<RefT>) -> bool {
    forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] tr(s, o) ==> forall|k: int| 0 <= k < o.len() ==> (#[trigger] o[k]).0
}

/// A leaf that emits nothing.
pub proof fn lemma_att_lang(l: Lang)
    ensures
        all_att(t_lang(l, nothing())),
{
}

/// A reference in an attribute value.
pub proof fn lemma_att_leaf()
    ensures
        all_att(name_leaf(true)),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] name_leaf(true)(s, o) implies forall|k: int| 0 <= k < o.len() ==> (#[trigger] o[k]).0 by {
        assert(o.len() == 1 && o[0].0);
    }
}

/// `A B`.
pub proof fn lemma_att_cat(a: Traced<RefT>, b: Traced<RefT>)
    requires
        all_att(a),
        all_att(b),
    ensures
        all_att(t_cat(a, b)),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] t_cat(a, b)(s, o) implies forall|k: int| 0 <= k < o.len() ==> (#[trigger] o[k]).0 by {
        let (i, j) = choose|i: int, j: int|
            0 <= i <= s.len() && 0 <= j <= o.len() && a(s.subrange(0, i), o.subrange(0, j)) && b(
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        assert forall|k: int| 0 <= k < o.len() implies (#[trigger] o[k]).0 by {
            if k < j {
                assert(o.subrange(0, j)[k] == o[k]);
            } else {
                assert(o.subrange(j, o.len() as int)[k - j] == o[k]);
            }
        }
    }
}

/// `A | B`.
pub proof fn lemma_att_alt(a: Traced<RefT>, b: Traced<RefT>)
    requires
        all_att(a),
        all_att(b),
    ensures
        all_att(t_alt(a, b)),
{
}

/// `A?`.
pub proof fn lemma_att_opt(a: Traced<RefT>)
    requires
        all_att(a),
    ensures
        all_att(t_opt(a)),
{
}

/// A run of `a`.
proof fn lemma_att_star_in(a: Traced<RefT>, s: Seq<u32>, o: Seq<RefT>)
    requires
        all_att(a),
        in_t_star(a, s, o),
    ensures
        forall|k: int| 0 <= k < o.len() ==> (#[trigger] o[k]).0,
    decreases s.len(),
{
    if s.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a(s.subrange(0, i), o.subrange(0, j)) && in_t_star(
                a,
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        lemma_att_star_in(a, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        assert forall|k: int| 0 <= k < o.len() implies (#[trigger] o[k]).0 by {
            if k < j {
                assert(o.subrange(0, j)[k] == o[k]);
            } else {
                assert(o.subrange(j, o.len() as int)[k - j] == o[k]);
            }
        }
    }
}

/// `A*`.
pub proof fn lemma_att_star(a: Traced<RefT>)
    requires
        all_att(a),
    ensures
        all_att(t_star(a)),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] t_star(a)(s, o) implies forall|k: int| 0 <= k < o.len() ==> (#[trigger] o[k]).0 by {
        lemma_att_star_in(a, s, o);
    }
}

/// **An attribute-list declaration's default values hold only references in an attribute value.**
pub proof fn lemma_attlist_att()
    ensures
        all_att(attlist_default_refs()),
{
    let p = nothing::<RefT>();
    let ea = name_leaf(true);
    lemma_att_leaf();
    let rf = reference_t(p, ea);
    lemma_att_lang(pruvo_xml_spec::references::p_char_ref());
    lemma_att_alt(ea, t_lang(pruvo_xml_spec::references::p_char_ref(), p));
    assert(rf == t_alt(ea, t_lang(pruvo_xml_spec::references::p_char_ref(), p)));
    // [10] AttValue, both quotes.
    let dq = t_alt(t_lang(class(pruvo_xml_spec::common::att_value_char_dquote()), p), rf);
    let sq = t_alt(t_lang(class(pruvo_xml_spec::common::att_value_char_squote()), p), rf);
    lemma_att_lang(class(pruvo_xml_spec::common::att_value_char_dquote()));
    lemma_att_lang(class(pruvo_xml_spec::common::att_value_char_squote()));
    lemma_att_alt(t_lang(class(pruvo_xml_spec::common::att_value_char_dquote()), p), rf);
    lemma_att_alt(t_lang(class(pruvo_xml_spec::common::att_value_char_squote()), p), rf);
    lemma_att_star(dq);
    lemma_att_star(sq);
    lemma_att_lang(lit(str("\"")));
    lemma_att_lang(lit(str("'")));
    lemma_att_cat(t_star(dq), t_lang(lit(str("\"")), p));
    lemma_att_cat(t_star(sq), t_lang(lit(str("'")), p));
    lemma_att_cat(t_lang(lit(str("\"")), p), t_cat(t_star(dq), t_lang(lit(str("\"")), p)));
    lemma_att_cat(t_lang(lit(str("'")), p), t_cat(t_star(sq), t_lang(lit(str("'")), p)));
    let av = att_value_t(p, p, ea);
    lemma_att_alt(
        t_cat(t_lang(lit(str("\"")), p), t_cat(t_star(dq), t_lang(lit(str("\"")), p))),
        t_cat(t_lang(lit(str("'")), p), t_cat(t_star(sq), t_lang(lit(str("'")), p))),
    );
    assert(all_att(av));
    // [60] DefaultDecl.
    lemma_att_lang(lit(str("#REQUIRED")));
    lemma_att_lang(lit(str("#IMPLIED")));
    lemma_att_lang(lit(str("#FIXED")));
    lemma_att_lang(pruvo_xml_spec::common::p_s());
    let fx = t_cat(t_lang(lit(str("#FIXED")), p), t_lang(pruvo_xml_spec::common::p_s(), p));
    lemma_att_cat(t_lang(lit(str("#FIXED")), p), t_lang(pruvo_xml_spec::common::p_s(), p));
    lemma_att_opt(fx);
    lemma_att_cat(t_opt(fx), av);
    lemma_att_alt(t_lang(lit(str("#IMPLIED")), p), t_cat(t_opt(fx), av));
    lemma_att_alt(t_lang(lit(str("#REQUIRED")), p), t_alt(t_lang(lit(str("#IMPLIED")), p), t_cat(t_opt(fx), av)));
    let dd = default_decl_t(p, p, ea);
    assert(all_att(dd));
    // [53] AttDef.
    let s_ = t_lang(pruvo_xml_spec::common::p_s(), p);
    let nm = t_lang(pruvo_xml_spec::names::p_name_grammar(), p);
    let ty = t_lang(pruvo_xml_spec::attlist::p_att_type(), p);
    lemma_att_lang(pruvo_xml_spec::names::p_name_grammar());
    lemma_att_lang(pruvo_xml_spec::attlist::p_att_type());
    lemma_att_cat(s_, dd);
    lemma_att_cat(ty, t_cat(s_, dd));
    lemma_att_cat(s_, t_cat(ty, t_cat(s_, dd)));
    lemma_att_cat(nm, t_cat(s_, t_cat(ty, t_cat(s_, dd))));
    lemma_att_cat(s_, t_cat(nm, t_cat(s_, t_cat(ty, t_cat(s_, dd)))));
    let ad = att_def_t(p, p, ea);
    assert(all_att(ad));
    // [52] AttlistDecl.
    lemma_att_lang(lit(str("<!ATTLIST")));
    lemma_att_lang(lit(str(">")));
    let gt = t_lang(lit(str(">")), p);
    lemma_att_star(ad);
    lemma_att_opt(s_);
    lemma_att_cat(t_opt(s_), gt);
    lemma_att_cat(t_star(ad), t_cat(t_opt(s_), gt));
    lemma_att_cat(nm, t_cat(t_star(ad), t_cat(t_opt(s_), gt)));
    lemma_att_cat(s_, t_cat(nm, t_cat(t_star(ad), t_cat(t_opt(s_), gt))));
    lemma_att_cat(t_lang(lit(str("<!ATTLIST")), p), t_cat(s_, t_cat(nm, t_cat(t_star(ad), t_cat(t_opt(s_), gt)))));
    assert(attlist_default_refs() == attlist_decl_t(p, p, ea));
}

} // verus!
