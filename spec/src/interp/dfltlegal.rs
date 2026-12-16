//! Default values read only legal character references (decision 0012, point 8, the existence
//! half, step 2).
//!
//! WFC Legal Character holds of the DTD as read (`expansion::entities_legal_characters`, through
//! `int_subset_legal_chars` of `dtd_text`). A default value of an `AttlistDecl` of the DTD as read
//! (`params::dtd_roots`) is in that text, so it is covered: every declaration the reading records
//! as a root is written whole into its output, after a run of whole declarations and white space
//! (`lemma_roots_in_text`); a declaration there is one of the pieces of any reading of the output
//! as declarations and white space (`interp::unique::lemma_aligned`).

#[cfg(verus_only)]
use crate::attlist::p_att_type;
#[cfg(verus_only)]
use crate::attlist::{p_att_def, p_attlist_decl, p_default_decl};
#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::common::{
    att_value_char_dquote, att_value_char_squote, entity_value_char_dquote,
    entity_value_char_squote, p_att_value, p_entity_value, space,
};
#[cfg(verus_only)]
use crate::defaults::attlist_default;
#[cfg(verus_only)]
use crate::dtd::p_decl_sep;
#[cfg(verus_only)]
use crate::dtd::{markupdecl_without_pe, p_markupdecl, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use crate::entity_decl::{
    entity_decl_with, entity_def_with, ge_decl_with, p_entity_decl, pe_decl_with, pe_def_with,
};
#[cfg(verus_only)]
use crate::expansion::{
    att_def_legal, att_value_legal, attlist_decl_legal, default_decl_legal, entity_value_legal,
    int_subset_legal_chars, legal_char_ref, markupdecl_legal_chars, reference_legal,
};
#[cfg(verus_only)]
use crate::expansion::{
    att_def_t, att_value_t, char_leaf, entity_ref_quiet, name_leaf, nothing, reference_t,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::defaults::lemma_default_positions;
#[cfg(verus_only)]
use crate::interp::entities::lemma_cat_in;
#[cfg(verus_only)]
use crate::interp::fuel::{lemma_sub_cat, lemma_sub_star, sub};
#[cfg(verus_only)]
use crate::interp::normexists::any_g;
#[cfg(verus_only)]
use crate::interp::refscan::{
    RefT, Sc, cleaf, eleaf, lcons, lemma_lcons_att_type, lemma_lcons_attlist_lits, lemma_lcons_cat,
    lemma_lcons_names, lemma_lcons_opt, lemma_lcons_s, lemma_scan_concat, lemma_tagree_alt,
    lemma_tagree_att_def, lemma_tagree_cat, lemma_tagree_lang, lemma_tagree_opt, lemma_tagree_star,
    lemma_tagree_tags, lemma_tcons_att_def, lemma_tcons_att_value, lemma_tcons_cat,
    lemma_tcons_lang, lemma_tcons_star, np, scan, tagree, tcons,
};
#[cfg(verus_only)]
use crate::interp::simtrace::{
    Rel, lemma_sim_alt, lemma_sim_cat, lemma_sim_lang, lemma_sim_opt, lemma_sim_star, rel_ok, sim,
};
#[cfg(verus_only)]
use crate::interp::unique::{anything, atoms_ok, lemma_aligned, space_atom};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::params::*;
#[cfg(verus_only)]
use crate::references::wfc_legal_character;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_pe_reference, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

// --- The output of the reading ---------------------------------------------------------------------

/// A run of whole [29] `markupdecl`s and white space.
pub open spec fn decls(w: Seq<u32>) -> bool {
    in_star(alt(p_markupdecl(), p_s()), w)
}

/// Runs of declarations and white space concatenate.
pub proof fn lemma_decls_cat(x: Seq<u32>, y: Seq<u32>)
    requires
        decls(x),
        decls(y),
    ensures
        decls(x + y),
    decreases x.len(),
{
    let a = alt(p_markupdecl(), p_s());
    if x.len() == 0 {
        assert(x + y =~= y);
    } else {
        let i = choose|i: int| 1 <= i <= x.len() && #[trigger] a(x.subrange(0, i)) && in_star(a, x.subrange(i, x.len() as int));
        lemma_decls_cat(x.subrange(i, x.len() as int), y);
        assert((x + y).subrange(0, i) =~= x.subrange(0, i));
        assert((x + y).subrange(i, (x + y).len() as int) =~= x.subrange(i, x.len() as int) + y);
    }
}

/// One piece is a run.
pub proof fn lemma_decls_one(x: Seq<u32>)
    requires
        alt(p_markupdecl(), p_s())(x),
        x.len() > 0,
    ensures
        decls(x),
{
    crate::interp::ends::lemma_star_append(alt(p_markupdecl(), p_s()), Seq::empty(), x);
    assert(Seq::<u32>::empty() + x =~= x);
}

/// A single space is a run.
pub proof fn lemma_decls_space()
    ensures
        decls(str(" ")),
{
    reveal_strlit(" ");
    assert(p_s()(str(" "))) by {
        crate::interp::grammar::lemma_plus_class(crate::common::space(), str(" "));
    }
    lemma_decls_one(str(" "));
}

/// The root `rr` is written whole into the output `o` of a reading that started after `pre`:
/// its prefix is `pre` and a run `w` of the output, and the declaration follows `w` in `o`.
pub open spec fn in_out(pre: Seq<u32>, o: Seq<u32>, rr: DefaultRoot) -> bool {
    exists|w: Seq<u32>, u: Seq<u32>| #![trigger w + rr.3 + u] rr.0 == pre + w && decls(w) && w + rr.3 + u == o
}

/// `in_out` over a longer output.
proof fn lemma_in_out_more(pre: Seq<u32>, o: Seq<u32>, o2: Seq<u32>, rr: DefaultRoot)
    requires
        in_out(pre, o, rr),
    ensures
        in_out(pre, o + o2, rr),
{
    let (w, u) = choose|w: Seq<u32>, u: Seq<u32>| #![trigger w + rr.3 + u] rr.0 == pre + w && decls(w) && w + rr.3 + u == o;
    assert(w + rr.3 + (u + o2) == o + o2);
}

/// `in_out` after an output `o1` that is a run.
proof fn lemma_in_out_after(pre: Seq<u32>, o1: Seq<u32>, o2: Seq<u32>, rr: DefaultRoot)
    requires
        decls(o1),
        in_out(pre + o1, o2, rr),
    ensures
        in_out(pre, o1 + o2, rr),
{
    let (w, u) = choose|w: Seq<u32>, u: Seq<u32>| #![trigger w + rr.3 + u] rr.0 == (pre + o1) + w && decls(w) && w + rr.3 + u == o2;
    lemma_decls_cat(o1, w);
    assert(rr.0 == pre + (o1 + w));
    assert((o1 + w) + rr.3 + u == o1 + o2);
}

/// `in_out` inside a parameter entity's text: the reading starts after `pre + " "` and its
/// output is wrapped in spaces.
proof fn lemma_in_out_pe(pre: Seq<u32>, o: Seq<u32>, rr: DefaultRoot)
    requires
        in_out(pre + str(" "), o, rr),
    ensures
        in_out(pre, str(" ") + o + str(" "), rr),
{
    let (w, u) = choose|w: Seq<u32>, u: Seq<u32>| #![trigger w + rr.3 + u] rr.0 == (pre + str(" ")) + w && decls(w) && w + rr.3 + u == o;
    lemma_decls_space();
    lemma_decls_cat(str(" "), w);
    assert(rr.0 == pre + (str(" ") + w));
    assert((str(" ") + w) + rr.3 + (u + str(" ")) == str(" ") + o + str(" "));
}

/// **An item's output is a run, and every root it reads is written whole into it.**
#[verifier::spinoff_prover]
proof fn lemma_item_roots(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        item()(it),
        read_item(f, sa, pre, own, cut, stack, it) is Ok,
    ensures
        decls(read_item(f, sa, pre, own, cut, stack, it)->Ok_0),
        forall|k: int|
            0 <= k < roots_item(f, sa, pre, own, cut, stack, it).len() ==> in_out(
                pre,
                read_item(f, sa, pre, own, cut, stack, it)->Ok_0,
                #[trigger] roots_item(f, sa, pre, own, cut, stack, it)[k],
            ),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(crate::params::entity_or_attlist_decl);
    hide(pe_binds);
    hide(crate::attlist::p_attlist_decl);
    hide(p_markupdecl);
    hide(markupdecl_without_pe);
    hide(p_s);
    let o = read_item(f, sa, pre, own, cut, stack, it)->Ok_0;
    let rs = roots_item(f, sa, pre, own, cut, stack, it);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && stack.len() == 0 && !pe_binds(own, n, crate::entity_decl::p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let g = (f - 1) as nat;
                let pre2 = pre + str(" ");
                lemma_text_roots(g, sa, pre2, own, cut, stack.push(n), r);
                let o2 = read_text(g, sa, pre2, own, cut, stack.push(n), r)->Ok_0;
                assert(o == str(" ") + o2 + str(" "));
                lemma_decls_space();
                lemma_decls_cat(str(" "), o2);
                lemma_decls_cat(str(" ") + o2, str(" "));
                assert(rs == roots_text(g, sa, pre2, own, cut, stack.push(n), r));
                assert forall|k: int| 0 <= k < rs.len() implies in_out(pre, o, #[trigger] rs[k]) by {
                    lemma_in_out_pe(pre, o2, rs[k]);
                }
            } else {
                assert(rs.len() == 0);
                assert(o.len() == 0);
                assert(decls(o));
            }
        } else {
            assert(rs.len() == 0);
            assert(o.len() == 0);
            assert(decls(o));
        }
    } else if cut && crate::params::entity_or_attlist_decl()(it) {
        assert(rs.len() == 0);
        assert(o.len() == 0);
        assert(decls(o));
    } else {
        assert(o == it);
        reveal(markupdecl_without_pe);
        reveal(p_s);
        if markupdecl_without_pe()(it) {
            crate::interp::fuel::lemma_markupdecl_without_pe(it);
        }
        if p_pe_reference()(it) {
            crate::interp::references::lemma_pe_reference_shape(it);
        }
        assert(markupdecl_without_pe()(it) || p_s()(it));
        assert(it.len() > 0) by {
            reveal(p_markupdecl);
            if markupdecl_without_pe()(it) {
                crate::interp::unique::lemma_markupdecl_lt(it);
            } else {
                crate::interp::grammar::lemma_plus_class(crate::common::space(), it);
            }
        }
        lemma_decls_one(it);
        if crate::attlist::p_attlist_decl()(it) {
            assert(rs == seq![(pre, own, stack.len() == 0, it)]);
            assert forall|k: int| 0 <= k < rs.len() implies in_out(pre, o, #[trigger] rs[k]) by {
                assert(rs[k] == (pre, own, stack.len() == 0, it));
                let e = Seq::<u32>::empty();
                assert(decls(e));
                assert(e + rs[k].3 + e == o);
                assert(rs[k].0 == pre + e);
            }
        } else {
            assert(rs.len() == 0);
        }
    }
}

/// **A text's output is a run, and every root it reads is written whole into it.**
#[verifier::spinoff_prover]
pub proof fn lemma_text_roots(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        read_text(f, sa, pre, own, cut, stack, t) is Ok,
    ensures
        decls(read_text(f, sa, pre, own, cut, stack, t)->Ok_0),
        forall|k: int|
            0 <= k < roots_text(f, sa, pre, own, cut, stack, t).len() ==> in_out(
                pre,
                read_text(f, sa, pre, own, cut, stack, t)->Ok_0,
                #[trigger] roots_text(f, sa, pre, own, cut, stack, t)[k],
            ),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(crate::params::entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    hide(crate::attlist::p_attlist_decl);
    hide(decls);
    let o = read_text(f, sa, pre, own, cut, stack, t)->Ok_0;
    let rs = roots_text(f, sa, pre, own, cut, stack, t);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        crate::interp::fuel::lemma_first_item_ok(t);
        assert(1 <= i <= t.len());
        let it = t.subrange(0, i);
        let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
            own + it
        } else {
            own
        };
        let rest = t.subrange(i, t.len() as int);
        let ri = read_item(f, sa, pre, own, cut, stack, it);
        assert(ri is Ok);
        let o1 = ri->Ok_0;
        let c1 = ri->Ok_1;
        lemma_item_roots(f, sa, pre, own, cut, stack, it);
        let rt = read_text(f, sa, pre + o1, own2, c1, stack, rest);
        assert(rt is Ok);
        let o2 = rt->Ok_0;
        lemma_text_roots(f, sa, pre + o1, own2, c1, stack, rest);
        assert(o == o1 + o2);
        lemma_decls_cat(o1, o2);
        let r1 = roots_item(f, sa, pre, own, cut, stack, it);
        let r2 = roots_text(f, sa, pre + o1, own2, c1, stack, rest);
        assert(rs == r1 + r2);
        assert forall|k: int| 0 <= k < rs.len() implies in_out(pre, o, #[trigger] rs[k]) by {
            if k < r1.len() {
                assert(rs[k] == r1[k]);
                lemma_in_out_more(pre, o1, o2, r1[k]);
            } else {
                assert(rs[k] == r2[k - r1.len()]);
                lemma_in_out_after(pre, o1, o2, r2[k - r1.len()]);
            }
        }
    } else {
        assert(o.len() == 0);
        reveal(decls);
        assert(decls(o));
        assert(rs.len() == 0);
    }
}

/// **Every `AttlistDecl` of the DTD as read is written whole into it**, after a run of whole
/// declarations and white space.
pub proof fn lemma_roots_in_text(sa: bool, x: Seq<u32>, k: int)
    requires
        dtd_read(sa, x) is Ok,
        0 <= k < dtd_roots(sa, x).len(),
    ensures
        decls(dtd_read(sa, x)->Ok_0),
        in_out(Seq::empty(), dtd_read(sa, x)->Ok_0, dtd_roots(sa, x)[k]),
{
    let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
    assert(dtd_read(sa, x) == dtd_read_at(f, sa, x));
    lemma_text_roots(f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x);
}

// --- The legal grammars are within the plain ones -------------------------------------------------

proof fn lemma_sub_alt(a1: Lang, a2: Lang, b1: Lang, b2: Lang)
    requires
        sub(a1, a2),
        sub(b1, b2),
    ensures
        sub(alt(a1, b1), alt(a2, b2)),
{
}

proof fn lemma_sub_opt(a1: Lang, a2: Lang)
    requires
        sub(a1, a2),
    ensures
        sub(opt(a1), opt(a2)),
{
}

proof fn lemma_sub_refl(a: Lang)
    ensures
        sub(a, a),
{
}

/// A legal [67] `Reference` is a `Reference`.
proof fn lemma_sub_reference()
    ensures
        sub(reference_legal(), p_reference()),
{
}

/// A quoted string whose pieces are in `a` is one whose pieces are in `b`, when `a` is within
/// `b`.
proof fn lemma_sub_quoted(q: Seq<u32>, a: Lang, b: Lang)
    requires
        sub(a, b),
    ensures
        sub(cat(lit(q), cat(star(a), lit(q))), cat(lit(q), cat(star(b), lit(q)))),
{
    lemma_sub_star(a, b);
    lemma_sub_refl(lit(q));
    lemma_sub_cat(star(a), star(b), lit(q), lit(q));
    lemma_sub_cat(lit(q), lit(q), cat(star(a), lit(q)), cat(star(b), lit(q)));
}

/// **A legal `AttValue` is an `AttValue`.**
pub proof fn lemma_sub_att_value()
    ensures
        sub(att_value_legal(), p_att_value()),
{
    lemma_sub_reference();
    lemma_sub_refl(class(att_value_char_dquote()));
    lemma_sub_refl(class(att_value_char_squote()));
    lemma_sub_alt(class(att_value_char_dquote()), class(att_value_char_dquote()), reference_legal(), p_reference());
    lemma_sub_alt(class(att_value_char_squote()), class(att_value_char_squote()), reference_legal(), p_reference());
    lemma_sub_quoted(str("\""), alt(class(att_value_char_dquote()), reference_legal()), alt(class(att_value_char_dquote()), p_reference()));
    lemma_sub_quoted(str("'"), alt(class(att_value_char_squote()), reference_legal()), alt(class(att_value_char_squote()), p_reference()));
}

/// **A legal `AttlistDecl` is an `AttlistDecl`.**
pub proof fn lemma_sub_attlist()
    ensures
        sub(attlist_decl_legal(), p_attlist_decl()),
{
    lemma_sub_att_value();
    let fx = opt(cat(lit(str("#FIXED")), p_s()));
    lemma_sub_refl(fx);
    lemma_sub_cat(fx, fx, att_value_legal(), p_att_value());
    lemma_sub_refl(lit(str("#IMPLIED")));
    lemma_sub_refl(lit(str("#REQUIRED")));
    lemma_sub_alt(lit(str("#IMPLIED")), lit(str("#IMPLIED")), cat(fx, att_value_legal()), cat(fx, p_att_value()));
    lemma_sub_alt(
        lit(str("#REQUIRED")),
        lit(str("#REQUIRED")),
        alt(lit(str("#IMPLIED")), cat(fx, att_value_legal())),
        alt(lit(str("#IMPLIED")), cat(fx, p_att_value())),
    );
    assert(sub(default_decl_legal(), p_default_decl()));
    lemma_sub_refl(p_s());
    lemma_sub_refl(p_att_type());
    lemma_sub_refl(p_name_grammar());
    lemma_sub_cat(p_s(), p_s(), default_decl_legal(), p_default_decl());
    lemma_sub_cat(p_att_type(), p_att_type(), cat(p_s(), default_decl_legal()), cat(p_s(), p_default_decl()));
    lemma_sub_cat(p_s(), p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal())), cat(p_att_type(), cat(p_s(), p_default_decl())));
    lemma_sub_cat(
        p_name_grammar(),
        p_name_grammar(),
        cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal()))),
        cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))),
    );
    lemma_sub_cat(
        p_s(),
        p_s(),
        cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal())))),
        cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))),
    );
    assert(sub(att_def_legal(), p_att_def()));
    lemma_sub_star(att_def_legal(), p_att_def());
    let tl = cat(opt(p_s()), lit(str(">")));
    lemma_sub_refl(tl);
    lemma_sub_cat(star(att_def_legal()), star(p_att_def()), tl, tl);
    lemma_sub_cat(p_name_grammar(), p_name_grammar(), cat(star(att_def_legal()), tl), cat(star(p_att_def()), tl));
    lemma_sub_cat(p_s(), p_s(), cat(p_name_grammar(), cat(star(att_def_legal()), tl)), cat(p_name_grammar(), cat(star(p_att_def()), tl)));
    lemma_sub_refl(lit(str("<!ATTLIST")));
    lemma_sub_cat(
        lit(str("<!ATTLIST")),
        lit(str("<!ATTLIST")),
        cat(p_s(), cat(p_name_grammar(), cat(star(att_def_legal()), tl))),
        cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), tl))),
    );
}

/// **An attribute-list declaration's character references, read in a tag, are [66] `CharRef`s.**
pub proof fn lemma_attlist_char_refs(d: Seq<u32>)
    requires
        p_attlist_decl()(d),
    ensures
        forall|k: int| 0 <= k < scan(true, Sc::Tag, d).1.len() ==> p_char_ref()(#[trigger] scan(true, Sc::Tag, d).1[k].1),
{
    crate::interp::refscan::lemma_tagree_attlist(true);
    crate::interp::refscan::lemma_tcons_attlist(true);
    let o = choose|o: Seq<RefT>| #[trigger] att_decl_chars()(d, o);
    assert(o == scan(true, Sc::Tag, d).1);
}

/// A legal `EntityValue` is an `EntityValue`.
pub proof fn lemma_sub_entity_value_legal()
    ensures
        sub(entity_value_legal(), p_entity_value()),
{
    lemma_sub_reference();
    let rq1 = alt(p_pe_reference(), reference_legal());
    let rq2 = alt(p_pe_reference(), p_reference());
    lemma_sub_refl(p_pe_reference());
    lemma_sub_alt(p_pe_reference(), p_pe_reference(), reference_legal(), p_reference());
    lemma_sub_refl(class(entity_value_char_dquote()));
    lemma_sub_refl(class(entity_value_char_squote()));
    lemma_sub_alt(class(entity_value_char_dquote()), class(entity_value_char_dquote()), rq1, rq2);
    lemma_sub_alt(class(entity_value_char_squote()), class(entity_value_char_squote()), rq1, rq2);
    lemma_sub_quoted(str("\""), alt(class(entity_value_char_dquote()), rq1), alt(class(entity_value_char_dquote()), rq2));
    lemma_sub_quoted(str("'"), alt(class(entity_value_char_squote()), rq1), alt(class(entity_value_char_squote()), rq2));
}

/// A legal `EntityDecl` is an `EntityDecl`.
proof fn lemma_sub_entity_decl()
    ensures
        sub(entity_decl_with(entity_value_legal()), p_entity_decl()),
{
    let ev1 = entity_value_legal();
    let ev2 = p_entity_value();
    lemma_sub_reference();
    let rq1 = alt(p_pe_reference(), reference_legal());
    let rq2 = alt(p_pe_reference(), p_reference());
    lemma_sub_refl(p_pe_reference());
    lemma_sub_alt(p_pe_reference(), p_pe_reference(), reference_legal(), p_reference());
    lemma_sub_refl(class(entity_value_char_dquote()));
    lemma_sub_refl(class(entity_value_char_squote()));
    lemma_sub_alt(class(entity_value_char_dquote()), class(entity_value_char_dquote()), rq1, rq2);
    lemma_sub_alt(class(entity_value_char_squote()), class(entity_value_char_squote()), rq1, rq2);
    lemma_sub_quoted(str("\""), alt(class(entity_value_char_dquote()), rq1), alt(class(entity_value_char_dquote()), rq2));
    lemma_sub_quoted(str("'"), alt(class(entity_value_char_squote()), rq1), alt(class(entity_value_char_squote()), rq2));
    assert(sub(ev1, ev2));
    let xn = cat(crate::entity_decl::p_external_id(), opt(crate::entity_decl::p_ndata_decl()));
    lemma_sub_refl(xn);
    lemma_sub_alt(ev1, ev2, xn, xn);
    let xi = crate::entity_decl::p_external_id();
    lemma_sub_refl(xi);
    lemma_sub_alt(ev1, ev2, xi, xi);
    let tl = cat(opt(p_s()), lit(str(">")));
    lemma_sub_refl(tl);
    lemma_sub_refl(p_s());
    lemma_sub_refl(p_name_grammar());
    lemma_sub_refl(lit(str("<!ENTITY")));
    lemma_sub_refl(lit(str("%")));
    // General entities.
    let d1 = entity_def_with(ev1);
    let d2 = entity_def_with(ev2);
    lemma_sub_cat(d1, d2, tl, tl);
    lemma_sub_cat(p_s(), p_s(), cat(d1, tl), cat(d2, tl));
    lemma_sub_cat(p_name_grammar(), p_name_grammar(), cat(p_s(), cat(d1, tl)), cat(p_s(), cat(d2, tl)));
    lemma_sub_cat(p_s(), p_s(), cat(p_name_grammar(), cat(p_s(), cat(d1, tl))), cat(p_name_grammar(), cat(p_s(), cat(d2, tl))));
    lemma_sub_cat(
        lit(str("<!ENTITY")),
        lit(str("<!ENTITY")),
        cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(d1, tl)))),
        cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(d2, tl)))),
    );
    assert(sub(ge_decl_with(ev1), ge_decl_with(ev2)));
    // Parameter entities.
    let e1 = pe_def_with(ev1);
    let e2 = pe_def_with(ev2);
    lemma_sub_cat(e1, e2, tl, tl);
    lemma_sub_cat(p_s(), p_s(), cat(e1, tl), cat(e2, tl));
    lemma_sub_cat(p_name_grammar(), p_name_grammar(), cat(p_s(), cat(e1, tl)), cat(p_s(), cat(e2, tl)));
    lemma_sub_cat(p_s(), p_s(), cat(p_name_grammar(), cat(p_s(), cat(e1, tl))), cat(p_name_grammar(), cat(p_s(), cat(e2, tl))));
    lemma_sub_cat(
        lit(str("%")),
        lit(str("%")),
        cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(e1, tl)))),
        cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(e2, tl)))),
    );
    lemma_sub_cat(
        p_s(),
        p_s(),
        cat(lit(str("%")), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(e1, tl))))),
        cat(lit(str("%")), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(e2, tl))))),
    );
    lemma_sub_cat(
        lit(str("<!ENTITY")),
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(e1, tl)))))),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(e2, tl)))))),
    );
    assert(sub(pe_decl_with(ev1), pe_decl_with(ev2)));
    lemma_sub_alt(ge_decl_with(ev1), ge_decl_with(ev2), pe_decl_with(ev1), pe_decl_with(ev2));
    assert(entity_def_with(ev2) == crate::entity_decl::p_entity_def());
    assert(ge_decl_with(ev2) == crate::entity_decl::p_ge_decl());
    assert(pe_def_with(ev2) == crate::entity_decl::p_pe_def());
    assert(pe_decl_with(ev2) == crate::entity_decl::p_pe_decl());
}

/// **A legal `markupdecl` is a `markupdecl`.**
pub proof fn lemma_sub_markupdecl()
    ensures
        sub(markupdecl_legal_chars(), p_markupdecl()),
{
    lemma_sub_attlist();
    lemma_sub_entity_decl();
    let ed = crate::element_decl::p_element_decl();
    let nd = crate::notation::p_notation_decl();
    let pc = alt(crate::pi::p_pi(), crate::comment::p_comment());
    lemma_sub_refl(ed);
    lemma_sub_refl(nd);
    lemma_sub_refl(pc);
    lemma_sub_alt(nd, nd, pc, pc);
    lemma_sub_alt(entity_decl_with(entity_value_legal()), p_entity_decl(), alt(nd, pc), alt(nd, pc));
    lemma_sub_alt(attlist_decl_legal(), p_attlist_decl(), alt(entity_decl_with(entity_value_legal()), alt(nd, pc)), alt(p_entity_decl(), alt(nd, pc)));
    lemma_sub_alt(
        ed,
        ed,
        alt(attlist_decl_legal(), alt(entity_decl_with(entity_value_legal()), alt(nd, pc))),
        alt(p_attlist_decl(), alt(p_entity_decl(), alt(nd, pc))),
    );
}

// --- Every recorded declaration is legal ---------------------------------------------------------

/// The boundaries of a reading of `x[i..]` as `l*`.
proof fn lemma_star_bounds(l: Lang, x: Seq<u32>, i: int) -> (b: Seq<int>)
    requires
        0 <= i <= x.len(),
        in_star(l, x.subrange(i, x.len() as int)),
    ensures
        b.len() >= 1,
        b[0] == i,
        b[b.len() - 1] == x.len(),
        forall|k: int| #![trigger b[k]] 0 <= k < b.len() - 1 ==> b[k] < b[k + 1] && l(x.subrange(b[k], b[k + 1])),
    decreases x.len() - i,
{
    if i == x.len() {
        seq![i]
    } else {
        let y = x.subrange(i, x.len() as int);
        let m = choose|m: int| 1 <= m <= y.len() && #[trigger] l(y.subrange(0, m)) && in_star(l, y.subrange(m, y.len() as int));
        assert(y.subrange(0, m) =~= x.subrange(i, i + m));
        assert(y.subrange(m, y.len() as int) =~= x.subrange(i + m, x.len() as int));
        let b2 = lemma_star_bounds(l, x, i + m);
        let b = seq![i] + b2;
        assert forall|k: int| #![trigger b[k]] 0 <= k < b.len() - 1 implies b[k] < b[k + 1] && l(x.subrange(b[k], b[k + 1])) by {
            if k == 0 {
                assert(b[1] == b2[0]);
            } else {
                assert(b[k] == b2[k - 1] && b[k + 1] == b2[k]);
            }
        }
        b
    }
}

/// White space is a `space_atom`.
proof fn lemma_s_atom(x: Seq<u32>, a: int, e: int)
    requires
        0 <= a <= e <= x.len(),
        p_s()(x.subrange(a, e)),
    ensures
        space_atom(x, a, e),
{
    crate::interp::grammar::lemma_plus_class(space(), x.subrange(a, e));
    assert forall|q: int| a <= q < e implies space()(#[trigger] x[q]) by {
        assert(x.subrange(a, e)[q - a] == x[q]);
    }
}

/// A run's reading as `markupdecl | S` is a split into atoms.
/// One piece of a run is an atom.
proof fn lemma_run_piece(o: Seq<u32>, a: int, e: int)
    requires
        0 <= a < e <= o.len(),
        alt(p_markupdecl(), p_s())(o.subrange(a, e)),
    ensures
        p_markupdecl()(o.subrange(a, e)) || space_atom(o, a, e),
{
    if !p_markupdecl()(o.subrange(a, e)) {
        lemma_s_atom(o, a, e);
    }
}

/// A run's reading as `markupdecl | S` is a split into atoms.
#[verifier::spinoff_prover]
pub proof fn lemma_decls_atoms(o: Seq<u32>) -> (b: Seq<int>)
    requires
        decls(o),
    ensures
        atoms_ok(o, b),
{
    hide(p_markupdecl);
    hide(p_s);
    assert(o.subrange(0, o.len() as int) =~= o);
    let b = lemma_star_bounds(alt(p_markupdecl(), p_s()), o, 0);
    assert forall|k: int| #![trigger b[k]] 0 <= k < b.len() - 1 implies b[k] < b[k + 1] && (p_markupdecl()(o.subrange(b[k], b[k + 1])) || space_atom(
        o,
        b[k],
        b[k + 1],
    )) by {
        lemma_bounds_in(o, b, k);
        lemma_bounds_in(o, b, k + 1);
        lemma_run_piece(o, b[k], b[k + 1]);
    }
    reveal(atoms_ok);
    b
}

/// The boundaries of `lemma_star_bounds` from 0 are within `x`.
proof fn lemma_bounds_in(x: Seq<u32>, b: Seq<int>, k: int)
    requires
        b.len() >= 1,
        b[0] == 0,
        b[b.len() - 1] == x.len(),
        forall|k2: int| #![trigger b[k2]] 0 <= k2 < b.len() - 1 ==> b[k2] < b[k2 + 1],
        0 <= k < b.len(),
    ensures
        0 <= b[k] <= x.len(),
    decreases b.len() - k,
{
    if k + 1 < b.len() {
        lemma_bounds_in(x, b, k + 1);
        assert(b[k] < b[k + 1]);
    }
    lemma_bounds_low(x, b, k);
}

proof fn lemma_bounds_low(x: Seq<u32>, b: Seq<int>, k: int)
    requires
        b.len() >= 1,
        b[0] == 0,
        forall|k2: int| #![trigger b[k2]] 0 <= k2 < b.len() - 1 ==> b[k2] < b[k2 + 1],
        0 <= k < b.len(),
    ensures
        0 <= b[k],
    decreases k,
{
    if k > 0 {
        lemma_bounds_low(x, b, k - 1);
        assert(b[k - 1] < b[k]);
    }
}

/// After whole declarations and white space, the next character of `x` is `<` or white space.
proof fn lemma_next_char(x: Seq<u32>, b: Seq<int>, p: int)
    requires
        atoms_ok(x, b),
        0 <= p < x.len(),
        decls(x.subrange(0, p)),
    ensures
        x[p] == 0x3C || space()(x[p]),
{
    hide(p_markupdecl);
    crate::interp::unique::lemma_atom(x, b, 0);
    let k2 = crate::interp::unique::lemma_walk_to(x, b, 0, 0, p);
    if b[k2] == p {
        if k2 + 1 >= b.len() {
            assert(b[b.len() - 1] == x.len());
        }
        assert(k2 + 1 < b.len());
        crate::interp::unique::lemma_atom(x, b, k2);
        crate::interp::unique::lemma_atom_bounds(x, b, k2 + 1);
        if p_markupdecl()(x.subrange(b[k2], b[k2 + 1])) {
            crate::interp::unique::lemma_markupdecl_lt(x.subrange(b[k2], b[k2 + 1]));
            assert(x.subrange(b[k2], b[k2 + 1])[0] == x[p]);
        }
    }
}

/// One piece of a declaration separator or legal declaration.
pub open spec fn legal_piece() -> Lang {
    alt(markupdecl_legal_chars(), p_decl_sep())
}

/// The legal reading `bl` of `o` has no parameter-entity reference from piece `kk` on: each piece
/// is a declaration or white space.
proof fn lemma_legal_pieces(o: Seq<u32>, b: Seq<int>, bl: Seq<int>, kk: int)
    requires
        atoms_ok(o, b),
        bl.len() >= 1,
        bl[0] == 0,
        bl[bl.len() - 1] == o.len(),
        forall|k: int| #![trigger bl[k]] 0 <= k < bl.len() - 1 ==> bl[k] < bl[k + 1] && legal_piece()(o.subrange(bl[k], bl[k + 1])),
        0 <= kk < bl.len(),
        decls(o.subrange(0, bl[kk])),
    ensures
        forall|k: int|
            #![trigger bl[k]]
            kk <= k < bl.len() - 1 ==> p_markupdecl()(o.subrange(bl[k], bl[k + 1])) || space_atom(o, bl[k], bl[k + 1]),
    decreases bl.len() - kk,
{
    hide(p_markupdecl);
    hide(markupdecl_legal_chars);
    if kk < bl.len() - 1 {
        lemma_bounds_in(o, bl, kk);
        lemma_bounds_in(o, bl, kk + 1);
        let piece = o.subrange(bl[kk], bl[kk + 1]);
        lemma_next_char(o, b, bl[kk]);
        assert(piece[0] == o[bl[kk]]);
        if p_pe_reference()(piece) {
            crate::interp::references::lemma_pe_reference_shape(piece);
        }
        if markupdecl_legal_chars()(piece) {
            lemma_sub_markupdecl();
        } else {
            lemma_s_atom(o, bl[kk], bl[kk + 1]);
        }
        assert(p_markupdecl()(piece) || p_s()(piece));
        crate::interp::ends::lemma_star_append(alt(p_markupdecl(), p_s()), o.subrange(0, bl[kk]), piece);
        assert(o.subrange(0, bl[kk]) + piece =~= o.subrange(0, bl[kk + 1]));
        lemma_legal_pieces(o, b, bl, kk + 1);
        if !p_markupdecl()(piece) {
            lemma_s_atom(o, bl[kk], bl[kk + 1]);
        }
    }
}

/// The legal reading of a run of declarations and white space is a split into atoms.
#[verifier::spinoff_prover]
proof fn lemma_legal_atoms(o: Seq<u32>) -> (bl: Seq<int>)
    requires
        decls(o),
        int_subset_legal_chars()(o),
    ensures
        atoms_ok(o, bl),
        forall|k: int| #![trigger bl[k]] 0 <= k < bl.len() - 1 ==> legal_piece()(o.subrange(bl[k], bl[k + 1])),
{
    hide(p_markupdecl);
    hide(markupdecl_legal_chars);
    hide(decls);
    hide(p_s);
    let b = lemma_decls_atoms(o);
    assert(o.subrange(0, o.len() as int) =~= o);
    let bl = lemma_star_bounds(legal_piece(), o, 0);
    assert(o.subrange(0, 0) =~= Seq::<u32>::empty());
    reveal(decls);
    assert(decls(o.subrange(0, 0)));
    lemma_legal_pieces(o, b, bl, 0);
    assert(atoms_ok(o, bl)) by {
        reveal(atoms_ok);
    }
    bl
}

/// A legal piece that is an `AttlistDecl` is a legal `AttlistDecl`.
#[verifier::spinoff_prover]
proof fn lemma_piece_attlist(it: Seq<u32>)
    requires
        legal_piece()(it),
        p_attlist_decl()(it),
    ensures
        attlist_decl_legal()(it),
{
    hide(attlist_decl_legal);
    crate::interp::unique::lemma_markupdecl_prefixes();
    let c2 = |x: u32| x == 0x41;
    assert(crate::interp::unique::char_at(p_attlist_decl(), 2, c2));
    assert(it.len() > 2 && c2(it[2]));
    assert(it[2] == 0x41);
    let c0 = |x: u32| x == 0x3C;
    assert(crate::interp::unique::char_at(p_markupdecl(), 0, c0));
    assert(p_markupdecl()(it));
    assert(c0(it[0]));
    if p_pe_reference()(it) {
        crate::interp::references::lemma_pe_reference_shape(it);
    }
    if p_s()(it) {
        crate::interp::grammar::lemma_plus_class(space(), it);
    }
    assert(markupdecl_legal_chars()(it));
    lemma_sub_entity_decl();
    assert(!crate::element_decl::p_element_decl()(it));
    assert(!entity_decl_with(entity_value_legal())(it));
    assert(!crate::notation::p_notation_decl()(it));
    assert(!crate::pi::p_pi()(it));
    assert(!crate::comment::p_comment()(it));
}

/// **Every `AttlistDecl` of the DTD as read is legal** when the DTD as read is
/// (`int_subset_legal_chars`): its default values hold only legal character references.
#[verifier::spinoff_prover]
pub proof fn lemma_root_legal(sa: bool, x: Seq<u32>, k: int)
    requires
        dtd_read(sa, x) is Ok,
        0 <= k < dtd_roots(sa, x).len(),
        int_subset_legal_chars()(dtd_read(sa, x)->Ok_0),
    ensures
        attlist_decl_legal()(dtd_roots(sa, x)[k].3),
{
    hide(p_markupdecl);
    hide(markupdecl_legal_chars);
    hide(p_attlist_decl);
    hide(attlist_decl_legal);
    hide(decls);
    hide(int_subset_legal_chars);
    hide(dtd_roots);
    hide(dtd_read);
    let o = dtd_read(sa, x)->Ok_0;
    let rr = dtd_roots(sa, x)[k];
    let it = rr.3;
    lemma_roots_in_text(sa, x, k);
    crate::interp::params::lemma_dtd_roots_attlist(sa, x);
    assert(p_attlist_decl()(it));
    assert(p_markupdecl()(it)) by {
        reveal(p_markupdecl);
    }
    let (w, u) = choose|w: Seq<u32>, u: Seq<u32>| #![trigger w + rr.3 + u] rr.0 == Seq::<u32>::empty() + w && decls(w) && w + rr.3 + u == o;
    let p = w.len() as int;
    let e = p + it.len();
    assert(o.subrange(0, p) =~= w);
    assert(o.subrange(p, e) =~= it);
    let bl = lemma_legal_atoms(o);
    reveal(decls);
    lemma_aligned(o, bl, p, e);
    let kk = choose|kk: int| 0 <= kk && kk + 1 < bl.len() && bl[kk] == p && #[trigger] bl[kk + 1] == e;
    assert(legal_piece()(it));
    lemma_piece_attlist(it);
}

// --- A default value inside its declaration ------------------------------------------------------

/// The start of an [52] `AttlistDecl` up to some of its [53] `AttDef`s:
/// `'<!ATTLIST' S Name AttDef*`.
pub open spec fn decl_head() -> Lang {
    cat(lit(str("<!ATTLIST")), cat(p_s(), cat(p_name_grammar(), star(p_att_def()))))
}

/// `decl_head`, traced with the leaves of the machine with flag `cr`.
pub open spec fn decl_head_t(cr: bool) -> Traced<RefT> {
    t_cat(
        t_lang(lit(str("<!ATTLIST")), np()),
        t_cat(t_lang(p_s(), np()), t_cat(t_lang(p_name_grammar(), np()), t_star(att_def_t(np(), cleaf(cr), eleaf(cr, true))))),
    )
}

/// `decl_head` leaves a tag as it is, and has a trace.
proof fn lemma_decl_head(cr: bool)
    ensures
        tcons(cr, decl_head_t(cr), Sc::Tag, Sc::Tag),
        tagree(decl_head_t(cr), decl_head()),
{
    let t = Sc::Tag;
    let ad = att_def_t(np(), cleaf(cr), eleaf(cr, true));
    lemma_lcons_attlist_lits(cr);
    lemma_lcons_s(cr);
    lemma_lcons_names(cr);
    lemma_tcons_lang(cr, lit(str("<!ATTLIST")), t, t);
    lemma_tcons_lang(cr, p_s(), t, t);
    lemma_tcons_lang(cr, p_name_grammar(), t, t);
    lemma_tcons_att_def(cr);
    lemma_tcons_star(cr, ad, t);
    lemma_tcons_cat(cr, t_lang(p_name_grammar(), np()), t_star(ad), t, t, t);
    lemma_tcons_cat(cr, t_lang(p_s(), np()), t_cat(t_lang(p_name_grammar(), np()), t_star(ad)), t, t, t);
    lemma_tcons_cat(cr, t_lang(lit(str("<!ATTLIST")), np()), t_cat(t_lang(p_s(), np()), t_cat(t_lang(p_name_grammar(), np()), t_star(ad))), t, t, t);
    lemma_tagree_lang(lit(str("<!ATTLIST")), np());
    lemma_tagree_lang(p_s(), np());
    lemma_tagree_lang(p_name_grammar(), np());
    lemma_tagree_att_def(cr);
    lemma_tagree_star(ad, p_att_def());
    lemma_tagree_cat(t_lang(p_name_grammar(), np()), t_star(ad), p_name_grammar(), star(p_att_def()));
    lemma_tagree_cat(t_lang(p_s(), np()), t_cat(t_lang(p_name_grammar(), np()), t_star(ad)), p_s(), cat(p_name_grammar(), star(p_att_def())));
    lemma_tagree_cat(
        t_lang(lit(str("<!ATTLIST")), np()),
        t_cat(t_lang(p_s(), np()), t_cat(t_lang(p_name_grammar(), np()), t_star(ad))),
        lit(str("<!ATTLIST")),
        cat(p_s(), cat(p_name_grammar(), star(p_att_def()))),
    );
}

/// The start of a binding [53] `AttDef` up to its default value: `S Name S AttType S ('#FIXED' S)?`.
pub open spec fn def_head() -> Lang {
    cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), opt(cat(lit(str("#FIXED")), p_s())))))))
}

/// `def_head` leaves a tag as it is and emits nothing.
proof fn lemma_def_head(cr: bool)
    ensures
        lcons(cr, def_head(), Sc::Tag, Sc::Tag),
{
    let t = Sc::Tag;
    lemma_lcons_attlist_lits(cr);
    lemma_lcons_s(cr);
    lemma_lcons_names(cr);
    lemma_lcons_att_type(cr);
    let fx = cat(lit(str("#FIXED")), p_s());
    lemma_lcons_cat(cr, lit(str("#FIXED")), p_s(), t, t, t);
    lemma_lcons_opt(cr, fx, t);
    lemma_lcons_cat(cr, p_s(), opt(fx), t, t, t);
    lemma_lcons_cat(cr, p_att_type(), cat(p_s(), opt(fx)), t, t, t);
    lemma_lcons_cat(cr, p_s(), cat(p_att_type(), cat(p_s(), opt(fx))), t, t, t);
    lemma_lcons_cat(cr, p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), opt(fx)))), t, t, t);
    lemma_lcons_cat(cr, p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), opt(fx))))), t, t, t);
}

/// The parts of a declaration with a default value: up to the binding definition, then up to
/// its value, the value, and the rest.
proof fn lemma_decl_parts(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>) -> (r: (int, int, int))
    requires
        attlist_default(d, n, a, v),
    ensures
        0 <= r.0 <= r.1 <= r.2 <= d.len(),
        decl_head()(d.subrange(0, r.0)),
        def_head()(d.subrange(r.0, r.1)),
        d.subrange(r.1, r.2) == v,
{
    let (p, e, t) = lemma_default_positions(d, n, a, v);
    let (s1, s3, s5, s6) = crate::interp::defaults::lemma_valued_parts(d, a, t, v, p, e);
    let s2 = s1 + a.len();
    let s4 = s3 + t.len();
    // Up to the binding definition.
    assert(sub(lit(n), p_name_grammar())) by {
        assert forall|w: Seq<u32>| #[trigger] lit(n)(w) implies p_name_grammar()(w) by {}
    }
    assert(sub(minus(p_att_def(), crate::normalize::att_def_for(a)), p_att_def()));
    lemma_sub_star(minus(p_att_def(), crate::normalize::att_def_for(a)), p_att_def());
    lemma_sub_cat(lit(n), p_name_grammar(), star(minus(p_att_def(), crate::normalize::att_def_for(a))), star(p_att_def()));
    lemma_sub_refl(p_s());
    lemma_sub_cat(
        p_s(),
        p_s(),
        cat(lit(n), star(minus(p_att_def(), crate::normalize::att_def_for(a)))),
        cat(p_name_grammar(), star(p_att_def())),
    );
    lemma_sub_refl(lit(str("<!ATTLIST")));
    lemma_sub_cat(
        lit(str("<!ATTLIST")),
        lit(str("<!ATTLIST")),
        cat(p_s(), cat(lit(n), star(minus(p_att_def(), crate::normalize::att_def_for(a))))),
        cat(p_s(), cat(p_name_grammar(), star(p_att_def()))),
    );
    assert(decl_head()(d.subrange(0, p)));
    // Up to the value.
    let fx = cat(lit(str("#FIXED")), p_s());
    assert(lit(a)(d.subrange(s1, s2)));
    assert(p_name_grammar()(d.subrange(s1, s2)));
    assert(p_att_type()(d.subrange(s3, s4)));
    lemma_cat_in(p_s(), opt(fx), d, s4, s5, s6);
    lemma_cat_in(p_att_type(), cat(p_s(), opt(fx)), d, s3, s4, s6);
    lemma_cat_in(p_s(), cat(p_att_type(), cat(p_s(), opt(fx))), d, s2, s3, s6);
    lemma_cat_in(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), opt(fx)))), d, s1, s2, s6);
    lemma_cat_in(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), opt(fx))))), d, p, s1, s6);
    (p, s6, e)
}

/// Scanning a `decl_head` from a tag ends in a tag.
proof fn lemma_scan_head(cr: bool, w: Seq<u32>)
    requires
        decl_head()(w),
    ensures
        scan(cr, Sc::Tag, w).0 == Sc::Tag,
{
    lemma_decl_head(cr);
    let o = choose|o: Seq<RefT>| #[trigger] decl_head_t(cr)(w, o);
}

/// Scanning a `def_head` from a tag ends in a tag, emitting nothing.
proof fn lemma_scan_def(cr: bool, w: Seq<u32>)
    requires
        def_head()(w),
    ensures
        scan(cr, Sc::Tag, w) == (Sc::Tag, Seq::<RefT>::empty()),
{
    lemma_def_head(cr);
}

/// Scanning an `AttValue` from a tag ends in a tag.
proof fn lemma_scan_value(cr: bool, v: Seq<u32>)
    requires
        p_att_value()(v),
    ensures
        scan(cr, Sc::Tag, v).0 == Sc::Tag,
{
    lemma_tagree_tags(cr);
    lemma_tcons_att_value(cr);
    let o = choose|o: Seq<RefT>| #[trigger] att_value_t(np(), cleaf(cr), eleaf(cr, true))(v, o);
}

/// **A default value's references are a block of its declaration's**: running the machine over
/// the declaration emits, at some point, exactly what it emits over the value.
#[verifier::spinoff_prover]
pub proof fn lemma_value_block(cr: bool, d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>) -> (r: (Seq<RefT>, Seq<RefT>))
    requires
        attlist_default(d, n, a, v),
    ensures
        scan(cr, Sc::Tag, d).1 == r.0 + scan(cr, Sc::Tag, v).1 + r.1,
{
    hide(scan);
    hide(decl_head);
    hide(def_head);
    let (p, q, e) = lemma_decl_parts(d, n, a, v);
    let a1 = d.subrange(0, p);
    let a2 = d.subrange(p, q);
    let a3 = d.subrange(q, e);
    let a4 = d.subrange(e, d.len() as int);
    assert(d =~= a1 + (a2 + (a3 + a4)));
    lemma_scan_head(cr, a1);
    lemma_scan_def(cr, a2);
    assert(p_att_value()(v));
    lemma_scan_value(cr, v);
    lemma_scan_concat(cr, Sc::Tag, a1, a2 + (a3 + a4));
    lemma_scan_concat(cr, Sc::Tag, a2, a3 + a4);
    lemma_scan_concat(cr, Sc::Tag, a3, a4);
    let o1 = scan(cr, Sc::Tag, a1).1;
    let ov = scan(cr, Sc::Tag, v).1;
    let o4 = scan(cr, Sc::Tag, a4).1;
    assert(scan(cr, Sc::Tag, d).1 =~= o1 + (Seq::<RefT>::empty() + (ov + o4)));
    assert(o1 + (Seq::<RefT>::empty() + (ov + o4)) =~= o1 + ov + o4);
    (o1, o4)
}

// --- The character references of a legal declaration ----------------------------------------------

/// [10] `AttValue`, traced, with `rf` for a [67] `Reference` (as `expansion::att_value_t`).
pub open spec fn av_with(rf: Traced<RefT>) -> Traced<RefT> {
    t_alt(
        t_cat(t_lang(lit(str("\"")), np()), t_cat(t_star(t_alt(t_lang(class(att_value_char_dquote()), np()), rf)), t_lang(lit(str("\"")), np()))),
        t_cat(t_lang(lit(str("'")), np()), t_cat(t_star(t_alt(t_lang(class(att_value_char_squote()), np()), rf)), t_lang(lit(str("'")), np()))),
    )
}

/// [60] `DefaultDecl`, traced, with `rf` for a `Reference` (as `expansion::default_decl_t`).
pub open spec fn dd_with(rf: Traced<RefT>) -> Traced<RefT> {
    t_alt(
        t_lang(lit(str("#REQUIRED")), np()),
        t_alt(t_lang(lit(str("#IMPLIED")), np()), t_cat(t_opt(t_cat(t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()))), av_with(rf))),
    )
}

/// [53] `AttDef`, traced, with `rf` for a `Reference` (as `expansion::att_def_t`).
pub open spec fn ad_with(rf: Traced<RefT>) -> Traced<RefT> {
    t_cat(
        t_lang(p_s(), np()),
        t_cat(t_lang(p_name_grammar(), np()), t_cat(t_lang(p_s(), np()), t_cat(t_lang(p_att_type(), np()), t_cat(t_lang(p_s(), np()), dd_with(rf))))),
    )
}

/// [52] `AttlistDecl`, traced, with `rf` for a `Reference` (as `expansion::attlist_decl_t`).
pub open spec fn al_with(rf: Traced<RefT>) -> Traced<RefT> {
    t_cat(
        t_lang(lit(str("<!ATTLIST")), np()),
        t_cat(
            t_lang(p_s(), np()),
            t_cat(t_lang(p_name_grammar(), np()), t_cat(t_star(ad_with(rf)), t_cat(t_opt(t_lang(p_s(), np())), t_lang(lit(str(">")), np())))),
        ),
    )
}

/// A [67] `Reference` to a legal character or an entity, traced with its character reference.
pub open spec fn legal_rf() -> Traced<RefT> {
    t_alt(entity_ref_quiet(), t_lang(legal_char_ref(), char_leaf()))
}

/// The plain trace of a declaration's character references is an instance.
proof fn lemma_al_plain()
    ensures
        al_with(reference_t(char_leaf(), entity_ref_quiet())) == att_decl_chars(),
{
    let rf = reference_t(char_leaf(), entity_ref_quiet());
    assert(av_with(rf) == att_value_t(np(), char_leaf(), entity_ref_quiet()));
    assert(dd_with(rf) == crate::expansion::default_decl_t(np(), char_leaf(), entity_ref_quiet()));
    assert(ad_with(rf) == att_def_t(np(), char_leaf(), entity_ref_quiet()));
}

/// The character references of a declaration, traced.
pub open spec fn att_decl_chars() -> Traced<RefT> {
    crate::expansion::attlist_decl_t(np(), char_leaf(), entity_ref_quiet())
}

/// A legal declaration has a trace that reads only legal character references.
proof fn lemma_tagree_legal()
    ensures
        tagree(al_with(legal_rf()), attlist_decl_legal()),
{
    let rf = legal_rf();
    lemma_tagree_lang(crate::references::p_entity_ref(), nothing::<RefT>());
    lemma_tagree_lang(legal_char_ref(), char_leaf());
    assert(entity_ref_quiet() == t_lang(crate::references::p_entity_ref(), nothing::<RefT>()));
    lemma_tagree_alt(entity_ref_quiet(), t_lang(legal_char_ref(), char_leaf()), crate::references::p_entity_ref(), legal_char_ref());
    assert(tagree(rf, reference_legal()));
    let dq = lit(str("\""));
    let sq = lit(str("'"));
    let cd = class(att_value_char_dquote());
    let cs = class(att_value_char_squote());
    lemma_tagree_lang(dq, np());
    lemma_tagree_lang(sq, np());
    lemma_tagree_lang(cd, np());
    lemma_tagree_lang(cs, np());
    lemma_tagree_alt(t_lang(cd, np()), rf, cd, reference_legal());
    lemma_tagree_alt(t_lang(cs, np()), rf, cs, reference_legal());
    lemma_tagree_star(t_alt(t_lang(cd, np()), rf), alt(cd, reference_legal()));
    lemma_tagree_star(t_alt(t_lang(cs, np()), rf), alt(cs, reference_legal()));
    lemma_tagree_cat(t_star(t_alt(t_lang(cd, np()), rf)), t_lang(dq, np()), star(alt(cd, reference_legal())), dq);
    lemma_tagree_cat(t_star(t_alt(t_lang(cs, np()), rf)), t_lang(sq, np()), star(alt(cs, reference_legal())), sq);
    lemma_tagree_cat(t_lang(dq, np()), t_cat(t_star(t_alt(t_lang(cd, np()), rf)), t_lang(dq, np())), dq, cat(star(alt(cd, reference_legal())), dq));
    lemma_tagree_cat(t_lang(sq, np()), t_cat(t_star(t_alt(t_lang(cs, np()), rf)), t_lang(sq, np())), sq, cat(star(alt(cs, reference_legal())), sq));
    lemma_tagree_alt(
        t_cat(t_lang(dq, np()), t_cat(t_star(t_alt(t_lang(cd, np()), rf)), t_lang(dq, np()))),
        t_cat(t_lang(sq, np()), t_cat(t_star(t_alt(t_lang(cs, np()), rf)), t_lang(sq, np()))),
        cat(dq, cat(star(alt(cd, reference_legal())), dq)),
        cat(sq, cat(star(alt(cs, reference_legal())), sq)),
    );
    assert(tagree(av_with(rf), att_value_legal()));
    let fx = t_cat(t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()));
    lemma_tagree_lang(lit(str("#FIXED")), np());
    lemma_tagree_lang(lit(str("#REQUIRED")), np());
    lemma_tagree_lang(lit(str("#IMPLIED")), np());
    lemma_tagree_lang(p_s(), np());
    lemma_tagree_lang(p_name_grammar(), np());
    lemma_tagree_lang(p_att_type(), np());
    lemma_tagree_lang(lit(str("<!ATTLIST")), np());
    lemma_tagree_lang(lit(str(">")), np());
    lemma_tagree_cat(t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()), lit(str("#FIXED")), p_s());
    lemma_tagree_opt(fx, cat(lit(str("#FIXED")), p_s()));
    lemma_tagree_cat(t_opt(fx), av_with(rf), opt(cat(lit(str("#FIXED")), p_s())), att_value_legal());
    lemma_tagree_alt(t_lang(lit(str("#IMPLIED")), np()), t_cat(t_opt(fx), av_with(rf)), lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_legal()));
    lemma_tagree_alt(
        t_lang(lit(str("#REQUIRED")), np()),
        t_alt(t_lang(lit(str("#IMPLIED")), np()), t_cat(t_opt(fx), av_with(rf))),
        lit(str("#REQUIRED")),
        alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_legal())),
    );
    assert(tagree(dd_with(rf), default_decl_legal()));
    let s_ = t_lang(p_s(), np());
    let dd = dd_with(rf);
    lemma_tagree_cat(s_, dd, p_s(), default_decl_legal());
    lemma_tagree_cat(t_lang(p_att_type(), np()), t_cat(s_, dd), p_att_type(), cat(p_s(), default_decl_legal()));
    lemma_tagree_cat(s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd)), p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal())));
    lemma_tagree_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd))),
        p_name_grammar(),
        cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal()))),
    );
    lemma_tagree_cat(
        s_,
        t_cat(t_lang(p_name_grammar(), np()), t_cat(s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd)))),
        p_s(),
        cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal())))),
    );
    let ad = ad_with(rf);
    assert(tagree(ad, att_def_legal()));
    lemma_tagree_star(ad, att_def_legal());
    lemma_tagree_opt(s_, p_s());
    let gt = t_lang(lit(str(">")), np());
    lemma_tagree_cat(t_opt(s_), gt, opt(p_s()), lit(str(">")));
    lemma_tagree_cat(t_star(ad), t_cat(t_opt(s_), gt), star(att_def_legal()), cat(opt(p_s()), lit(str(">"))));
    lemma_tagree_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(t_star(ad), t_cat(t_opt(s_), gt)),
        p_name_grammar(),
        cat(star(att_def_legal()), cat(opt(p_s()), lit(str(">")))),
    );
    lemma_tagree_cat(
        s_,
        t_cat(t_lang(p_name_grammar(), np()), t_cat(t_star(ad), t_cat(t_opt(s_), gt))),
        p_s(),
        cat(p_name_grammar(), cat(star(att_def_legal()), cat(opt(p_s()), lit(str(">"))))),
    );
    lemma_tagree_cat(
        t_lang(lit(str("<!ATTLIST")), np()),
        t_cat(s_, t_cat(t_lang(p_name_grammar(), np()), t_cat(t_star(ad), t_cat(t_opt(s_), gt)))),
        lit(str("<!ATTLIST")),
        cat(p_s(), cat(p_name_grammar(), cat(star(att_def_legal()), cat(opt(p_s()), lit(str(">")))))),
    );
}

/// The same trace, whose items are all legal.
pub open spec fn legal_same() -> Rel<RefT, RefT> {
    |s: Seq<u32>, o: Seq<RefT>, o2: Seq<RefT>| o2 == o && forall|k: int| 0 <= k < o.len() ==> wfc_legal_character((#[trigger] o[k]).1)
}

proof fn lemma_legal_same_ok()
    ensures
        rel_ok(legal_same(), any_g::<RefT>()),
{
    reveal(rel_ok);
    assert forall|s1: Seq<u32>, o1: Seq<RefT>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<RefT>, p2: Seq<RefT>|
        #![trigger legal_same()(s1 + s2, o1 + o2, p1 + p2)]
        legal_same()(s1, o1, p1) && legal_same()(s2, o2, p2) implies legal_same()(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (o1 + o2).len() implies wfc_legal_character((#[trigger] (o1 + o2)[k]).1) by {
            if k < o1.len() {
                assert((o1 + o2)[k] == o1[k]);
            } else {
                assert((o1 + o2)[k] == o2[k - o1.len()]);
            }
        }
    }
}

/// `sim` of the leaves that emit nothing.
proof fn lemma_sim_np(l: Lang)
    ensures
        sim(t_lang(l, np()), t_lang(l, np()), legal_same(), any_g::<RefT>()),
{
    lemma_sim_lang(l, np(), np(), legal_same(), any_g::<RefT>());
}

/// A trace that reads only legal character references is a plain one, all of whose items are
/// legal.
proof fn lemma_sim_legal()
    ensures
        sim(al_with(legal_rf()), att_decl_chars(), legal_same(), any_g::<RefT>()),
{
    let r = legal_same();
    let g = any_g::<RefT>();
    let rf1 = legal_rf();
    let rf2 = reference_t(char_leaf(), entity_ref_quiet());
    lemma_legal_same_ok();
    assert(sim(entity_ref_quiet(), entity_ref_quiet(), r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] entity_ref_quiet()(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] entity_ref_quiet()(s, o2) && r(s, o, o2) by {
            assert(r(s, o, o));
        }
    }
    let c1 = t_lang(legal_char_ref(), char_leaf());
    let c2 = t_lang(p_char_ref(), char_leaf());
    assert(sim(c1, c2, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] c1(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] c2(s, o2) && r(s, o, o2) by {
            assert(o == seq![(false, s)]);
            assert(wfc_legal_character(s));
            assert forall|k: int| 0 <= k < o.len() implies wfc_legal_character((#[trigger] o[k]).1) by {
                assert(o[k] == (false, s));
            }
            assert(c2(s, o));
            assert(r(s, o, o));
        }
    }
    lemma_sim_alt(entity_ref_quiet(), c1, entity_ref_quiet(), c2, r, g);
    assert(sim(rf1, rf2, r, g));
    let dq = lit(str("\""));
    let sq = lit(str("'"));
    let cd = class(att_value_char_dquote());
    let cs = class(att_value_char_squote());
    lemma_sim_np(dq);
    lemma_sim_np(sq);
    lemma_sim_np(cd);
    lemma_sim_np(cs);
    lemma_sim_alt(t_lang(cd, np()), rf1, t_lang(cd, np()), rf2, r, g);
    lemma_sim_alt(t_lang(cs, np()), rf1, t_lang(cs, np()), rf2, r, g);
    lemma_sim_star(t_alt(t_lang(cd, np()), rf1), t_alt(t_lang(cd, np()), rf2), r, g);
    lemma_sim_star(t_alt(t_lang(cs, np()), rf1), t_alt(t_lang(cs, np()), rf2), r, g);
    let d1 = t_star(t_alt(t_lang(cd, np()), rf1));
    let d2 = t_star(t_alt(t_lang(cd, np()), rf2));
    let e1 = t_star(t_alt(t_lang(cs, np()), rf1));
    let e2 = t_star(t_alt(t_lang(cs, np()), rf2));
    lemma_sim_cat(d1, t_lang(dq, np()), d2, t_lang(dq, np()), r, g);
    lemma_sim_cat(e1, t_lang(sq, np()), e2, t_lang(sq, np()), r, g);
    lemma_sim_cat(t_lang(dq, np()), t_cat(d1, t_lang(dq, np())), t_lang(dq, np()), t_cat(d2, t_lang(dq, np())), r, g);
    lemma_sim_cat(t_lang(sq, np()), t_cat(e1, t_lang(sq, np())), t_lang(sq, np()), t_cat(e2, t_lang(sq, np())), r, g);
    lemma_sim_alt(
        t_cat(t_lang(dq, np()), t_cat(d1, t_lang(dq, np()))),
        t_cat(t_lang(sq, np()), t_cat(e1, t_lang(sq, np()))),
        t_cat(t_lang(dq, np()), t_cat(d2, t_lang(dq, np()))),
        t_cat(t_lang(sq, np()), t_cat(e2, t_lang(sq, np()))),
        r,
        g,
    );
    assert(sim(av_with(rf1), av_with(rf2), r, g));
    lemma_sim_np(lit(str("#FIXED")));
    lemma_sim_np(lit(str("#REQUIRED")));
    lemma_sim_np(lit(str("#IMPLIED")));
    lemma_sim_np(p_s());
    lemma_sim_np(p_name_grammar());
    lemma_sim_np(p_att_type());
    lemma_sim_np(lit(str("<!ATTLIST")));
    lemma_sim_np(lit(str(">")));
    let fx = t_cat(t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()));
    lemma_sim_cat(t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()), t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()), r, g);
    lemma_sim_opt(fx, fx, r, g);
    lemma_sim_cat(t_opt(fx), av_with(rf1), t_opt(fx), av_with(rf2), r, g);
    let im = t_lang(lit(str("#IMPLIED")), np());
    let rq = t_lang(lit(str("#REQUIRED")), np());
    lemma_sim_alt(im, t_cat(t_opt(fx), av_with(rf1)), im, t_cat(t_opt(fx), av_with(rf2)), r, g);
    lemma_sim_alt(rq, t_alt(im, t_cat(t_opt(fx), av_with(rf1))), rq, t_alt(im, t_cat(t_opt(fx), av_with(rf2))), r, g);
    let dd1 = dd_with(rf1);
    let dd2 = dd_with(rf2);
    assert(sim(dd1, dd2, r, g));
    let s_ = t_lang(p_s(), np());
    let at = t_lang(p_att_type(), np());
    let nm = t_lang(p_name_grammar(), np());
    lemma_sim_cat(s_, dd1, s_, dd2, r, g);
    lemma_sim_cat(at, t_cat(s_, dd1), at, t_cat(s_, dd2), r, g);
    lemma_sim_cat(s_, t_cat(at, t_cat(s_, dd1)), s_, t_cat(at, t_cat(s_, dd2)), r, g);
    lemma_sim_cat(nm, t_cat(s_, t_cat(at, t_cat(s_, dd1))), nm, t_cat(s_, t_cat(at, t_cat(s_, dd2))), r, g);
    lemma_sim_cat(s_, t_cat(nm, t_cat(s_, t_cat(at, t_cat(s_, dd1)))), s_, t_cat(nm, t_cat(s_, t_cat(at, t_cat(s_, dd2)))), r, g);
    let ad1 = ad_with(rf1);
    let ad2 = ad_with(rf2);
    assert(sim(ad1, ad2, r, g));
    lemma_sim_star(ad1, ad2, r, g);
    lemma_sim_opt(s_, s_, r, g);
    let gt = t_lang(lit(str(">")), np());
    lemma_sim_cat(t_opt(s_), gt, t_opt(s_), gt, r, g);
    lemma_sim_cat(t_star(ad1), t_cat(t_opt(s_), gt), t_star(ad2), t_cat(t_opt(s_), gt), r, g);
    lemma_sim_cat(nm, t_cat(t_star(ad1), t_cat(t_opt(s_), gt)), nm, t_cat(t_star(ad2), t_cat(t_opt(s_), gt)), r, g);
    lemma_sim_cat(s_, t_cat(nm, t_cat(t_star(ad1), t_cat(t_opt(s_), gt))), s_, t_cat(nm, t_cat(t_star(ad2), t_cat(t_opt(s_), gt))), r, g);
    let kw = t_lang(lit(str("<!ATTLIST")), np());
    lemma_sim_cat(
        kw,
        t_cat(s_, t_cat(nm, t_cat(t_star(ad1), t_cat(t_opt(s_), gt)))),
        kw,
        t_cat(s_, t_cat(nm, t_cat(t_star(ad2), t_cat(t_opt(s_), gt)))),
        r,
        g,
    );
    lemma_al_plain();
}

/// The same trace.
pub open spec fn eq_rel() -> Rel<RefT, RefT> {
    |s: Seq<u32>, o: Seq<RefT>, o2: Seq<RefT>| o2 == o
}

/// Every item of a trace is a legal character reference's.
pub open spec fn legal_g() -> spec_fn(Seq<RefT>) -> bool {
    |o: Seq<RefT>| forall|k: int| 0 <= k < o.len() ==> wfc_legal_character((#[trigger] o[k]).1)
}

proof fn lemma_eq_legal_ok()
    ensures
        rel_ok(eq_rel(), legal_g()),
{
    reveal(rel_ok);
    assert forall|o: Seq<RefT>, i: int, j: int| legal_g()(o) && 0 <= i <= j <= o.len() implies #[trigger] legal_g()(o.subrange(i, j)) by {
        assert forall|k: int| 0 <= k < o.subrange(i, j).len() implies wfc_legal_character((#[trigger] o.subrange(i, j)[k]).1) by {
            assert(o.subrange(i, j)[k] == o[i + k]);
        }
    }
}

/// `sim` of the leaves that emit nothing, the other way.
proof fn lemma_sim_np_back(l: Lang)
    ensures
        sim(t_lang(l, np()), t_lang(l, np()), eq_rel(), legal_g()),
{
    lemma_sim_lang(l, np(), np(), eq_rel(), legal_g());
}

/// A plain trace of a declaration all of whose items are legal is a trace that reads only legal
/// character references.
proof fn lemma_sim_legal_back()
    ensures
        sim(att_decl_chars(), al_with(legal_rf()), eq_rel(), legal_g()),
{
    let r = eq_rel();
    let g = legal_g();
    let rf2 = reference_t(char_leaf(), entity_ref_quiet());
    let rf1 = legal_rf();
    lemma_eq_legal_ok();
    assert(sim(entity_ref_quiet(), entity_ref_quiet(), r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] entity_ref_quiet()(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] entity_ref_quiet()(s, o2) && r(s, o, o2) by {
            assert(r(s, o, o));
        }
    }
    let c1 = t_lang(legal_char_ref(), char_leaf());
    let c2 = t_lang(p_char_ref(), char_leaf());
    assert(sim(c2, c1, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] c2(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] c1(s, o2) && r(s, o, o2) by {
            assert(o == seq![(false, s)]);
            assert(o[0] == (false, s));
            assert(wfc_legal_character(s));
            assert(c1(s, o));
            assert(r(s, o, o));
        }
    }
    lemma_sim_alt(entity_ref_quiet(), c2, entity_ref_quiet(), c1, r, g);
    assert(sim(rf2, rf1, r, g));
    let dq = lit(str("\""));
    let sq = lit(str("'"));
    let cd = class(att_value_char_dquote());
    let cs = class(att_value_char_squote());
    lemma_sim_np_back(dq);
    lemma_sim_np_back(sq);
    lemma_sim_np_back(cd);
    lemma_sim_np_back(cs);
    lemma_sim_alt(t_lang(cd, np()), rf2, t_lang(cd, np()), rf1, r, g);
    lemma_sim_alt(t_lang(cs, np()), rf2, t_lang(cs, np()), rf1, r, g);
    lemma_sim_star(t_alt(t_lang(cd, np()), rf2), t_alt(t_lang(cd, np()), rf1), r, g);
    lemma_sim_star(t_alt(t_lang(cs, np()), rf2), t_alt(t_lang(cs, np()), rf1), r, g);
    let d2 = t_star(t_alt(t_lang(cd, np()), rf2));
    let d1 = t_star(t_alt(t_lang(cd, np()), rf1));
    let e2 = t_star(t_alt(t_lang(cs, np()), rf2));
    let e1 = t_star(t_alt(t_lang(cs, np()), rf1));
    lemma_sim_cat(d2, t_lang(dq, np()), d1, t_lang(dq, np()), r, g);
    lemma_sim_cat(e2, t_lang(sq, np()), e1, t_lang(sq, np()), r, g);
    lemma_sim_cat(t_lang(dq, np()), t_cat(d2, t_lang(dq, np())), t_lang(dq, np()), t_cat(d1, t_lang(dq, np())), r, g);
    lemma_sim_cat(t_lang(sq, np()), t_cat(e2, t_lang(sq, np())), t_lang(sq, np()), t_cat(e1, t_lang(sq, np())), r, g);
    lemma_sim_alt(
        t_cat(t_lang(dq, np()), t_cat(d2, t_lang(dq, np()))),
        t_cat(t_lang(sq, np()), t_cat(e2, t_lang(sq, np()))),
        t_cat(t_lang(dq, np()), t_cat(d1, t_lang(dq, np()))),
        t_cat(t_lang(sq, np()), t_cat(e1, t_lang(sq, np()))),
        r,
        g,
    );
    assert(sim(av_with(rf2), av_with(rf1), r, g));
    lemma_sim_np_back(lit(str("#FIXED")));
    lemma_sim_np_back(lit(str("#REQUIRED")));
    lemma_sim_np_back(lit(str("#IMPLIED")));
    lemma_sim_np_back(p_s());
    lemma_sim_np_back(p_name_grammar());
    lemma_sim_np_back(p_att_type());
    lemma_sim_np_back(lit(str("<!ATTLIST")));
    lemma_sim_np_back(lit(str(">")));
    let fx = t_cat(t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()));
    lemma_sim_cat(t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()), t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()), r, g);
    lemma_sim_opt(fx, fx, r, g);
    lemma_sim_cat(t_opt(fx), av_with(rf2), t_opt(fx), av_with(rf1), r, g);
    let im = t_lang(lit(str("#IMPLIED")), np());
    let rq = t_lang(lit(str("#REQUIRED")), np());
    lemma_sim_alt(im, t_cat(t_opt(fx), av_with(rf2)), im, t_cat(t_opt(fx), av_with(rf1)), r, g);
    lemma_sim_alt(rq, t_alt(im, t_cat(t_opt(fx), av_with(rf2))), rq, t_alt(im, t_cat(t_opt(fx), av_with(rf1))), r, g);
    let dd2 = dd_with(rf2);
    let dd1 = dd_with(rf1);
    assert(sim(dd2, dd1, r, g));
    let s_ = t_lang(p_s(), np());
    let at = t_lang(p_att_type(), np());
    let nm = t_lang(p_name_grammar(), np());
    lemma_sim_cat(s_, dd2, s_, dd1, r, g);
    lemma_sim_cat(at, t_cat(s_, dd2), at, t_cat(s_, dd1), r, g);
    lemma_sim_cat(s_, t_cat(at, t_cat(s_, dd2)), s_, t_cat(at, t_cat(s_, dd1)), r, g);
    lemma_sim_cat(nm, t_cat(s_, t_cat(at, t_cat(s_, dd2))), nm, t_cat(s_, t_cat(at, t_cat(s_, dd1))), r, g);
    lemma_sim_cat(s_, t_cat(nm, t_cat(s_, t_cat(at, t_cat(s_, dd2)))), s_, t_cat(nm, t_cat(s_, t_cat(at, t_cat(s_, dd1)))), r, g);
    let ad2 = ad_with(rf2);
    let ad1 = ad_with(rf1);
    assert(sim(ad2, ad1, r, g));
    lemma_sim_star(ad2, ad1, r, g);
    lemma_sim_opt(s_, s_, r, g);
    let gt = t_lang(lit(str(">")), np());
    lemma_sim_cat(t_opt(s_), gt, t_opt(s_), gt, r, g);
    lemma_sim_cat(t_star(ad2), t_cat(t_opt(s_), gt), t_star(ad1), t_cat(t_opt(s_), gt), r, g);
    lemma_sim_cat(nm, t_cat(t_star(ad2), t_cat(t_opt(s_), gt)), nm, t_cat(t_star(ad1), t_cat(t_opt(s_), gt)), r, g);
    lemma_sim_cat(s_, t_cat(nm, t_cat(t_star(ad2), t_cat(t_opt(s_), gt))), s_, t_cat(nm, t_cat(t_star(ad1), t_cat(t_opt(s_), gt))), r, g);
    let kw = t_lang(lit(str("<!ATTLIST")), np());
    lemma_sim_cat(
        kw,
        t_cat(s_, t_cat(nm, t_cat(t_star(ad2), t_cat(t_opt(s_), gt)))),
        kw,
        t_cat(s_, t_cat(nm, t_cat(t_star(ad1), t_cat(t_opt(s_), gt)))),
        r,
        g,
    );
    lemma_al_plain();
}

/// **A declaration whose character references are all legal is legal**: the converse of
/// `lemma_decl_chars_legal`.
pub proof fn lemma_decl_legal_back(d: Seq<u32>)
    requires
        p_attlist_decl()(d),
        forall|k: int| 0 <= k < scan(true, Sc::Tag, d).1.len() ==> wfc_legal_character((#[trigger] scan(true, Sc::Tag, d).1[k]).1),
    ensures
        attlist_decl_legal()(d),
{
    crate::interp::refscan::lemma_tagree_attlist(true);
    crate::interp::refscan::lemma_tcons_attlist(true);
    crate::interp::refscan::lemma_leaves();
    assert(cleaf(true) == char_leaf());
    assert(eleaf(true, true) == entity_ref_quiet());
    let o = choose|o: Seq<RefT>| #[trigger] att_decl_chars()(d, o);
    assert(o == scan(true, Sc::Tag, d).1);
    assert(legal_g()(o));
    lemma_sim_legal_back();
    let o2 = choose|o2: Seq<RefT>| #[trigger] al_with(legal_rf())(d, o2) && eq_rel()(d, o, o2);
    lemma_tagree_legal();
}

/// **A legal declaration's character references are legal**: the machine with flag `cr` emits
/// only legal character references over it.
pub proof fn lemma_decl_chars_legal(d: Seq<u32>)
    requires
        attlist_decl_legal()(d),
    ensures
        forall|k: int| 0 <= k < scan(true, Sc::Tag, d).1.len() ==> wfc_legal_character((#[trigger] scan(true, Sc::Tag, d).1[k]).1),
{
    lemma_tagree_legal();
    let o = choose|o: Seq<RefT>| #[trigger] al_with(legal_rf())(d, o);
    lemma_sim_legal();
    let o2 = choose|o2: Seq<RefT>| #[trigger] att_decl_chars()(d, o2) && legal_same()(d, o, o2);
    crate::interp::refscan::lemma_tcons_attlist(true);
    crate::interp::refscan::lemma_leaves();
    assert(cleaf(true) == char_leaf());
    assert(eleaf(true, true) == entity_ref_quiet());
}

/// **A default value of a legal declaration reads only legal character references.**
pub proof fn lemma_default_chars_legal(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>, cs: Seq<RefT>)
    requires
        attlist_default(d, n, a, v),
        attlist_decl_legal()(d),
        att_value_t(nothing::<RefT>(), char_leaf(), entity_ref_quiet())(v, cs),
    ensures
        forall|k: int| 0 <= k < cs.len() ==> wfc_legal_character((#[trigger] cs[k]).1),
{
    let (o1, o2) = lemma_value_block(true, d, n, a, v);
    lemma_decl_chars_legal(d);
    lemma_tcons_att_value(true);
    crate::interp::refscan::lemma_leaves();
    assert(cleaf(true) == char_leaf());
    assert(eleaf(true, true) == entity_ref_quiet());
    assert(np() == nothing::<RefT>());
    assert(scan(true, Sc::Tag, v).1 == cs);
    let all = scan(true, Sc::Tag, d).1;
    assert forall|k: int| 0 <= k < cs.len() implies wfc_legal_character((#[trigger] cs[k]).1) by {
        assert(all[o1.len() + k] == cs[k]);
    }
}

/// **A default value's references are among its declaration's** (`attlist_default_refs`).
pub proof fn lemma_default_refs_in(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>, vs: Seq<RefT>, kv: int)
    requires
        attlist_default(d, n, a, v),
        p_attlist_decl()(d),
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs),
        0 <= kv < vs.len(),
    ensures
        exists|ns: Seq<RefT>, kk: int| #![trigger crate::expansion::attlist_default_refs()(d, ns), ns[kk]] crate::expansion::attlist_default_refs()(d, ns) && 0 <= kk < ns.len() && ns[kk] == vs[kv],
{
    let (o1, o2) = lemma_value_block(false, d, n, a, v);
    crate::interp::refscan::lemma_attlist_default_refs_scan();
    crate::interp::refscan::lemma_att_value_refs_scan();
    assert(np() == nothing::<RefT>());
    let ns = scan(false, Sc::Tag, d).1;
    assert(crate::expansion::attlist_default_refs()(d, ns));
    assert(ns[o1.len() + kv] == vs[kv]);
}

} // verus!
