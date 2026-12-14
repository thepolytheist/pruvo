//! The bound on the reading's fuel (decision 0007, follow-up, step 3): reading the internal
//! subset `x` with fuel `x.len()` never runs out (`lemma_dtd_read_fuel`).
//!
//! Every internal parameter-entity declaration the reading can see is in `fam(x)`: an item of
//! `x`, or an item of the replacement text of one in `fam(x)`. A declaration is at least 16
//! characters longer than its replacement text, so `fam(x)` has at most `x.len() / 16` members
//! (`lemma_fam_card`). The parameter entities being included are distinct (No Recursion) and
//! each has its binding declaration in `fam(x)`, which is one of the items the reading emitted
//! (`interp::unique::lemma_aligned`), so there are never more of them than `fam(x)` has.

#[cfg(verus_only)]
use crate::common::{entity_value_char_dquote, entity_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::common::{p_entity_value, space};
#[cfg(verus_only)]
use crate::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use crate::dtd::{entity_value_without_pe, markupdecl_without_pe, p_markupdecl};
#[cfg(verus_only)]
use crate::entity_decl::*;
#[cfg(verus_only)]
use crate::expansion::*;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::entities::lemma_ev_shape;
#[cfg(verus_only)]
use crate::interp::entities::{lemma_cat_in, lemma_mid};
#[cfg(verus_only)]
use crate::interp::expansion::lemma_rt_piece;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use crate::interp::params::*;
#[cfg(verus_only)]
use crate::interp::traced::lemma_t_star_first;
#[cfg(verus_only)]
use crate::interp::unique::*;
#[cfg(verus_only)]
use crate::names::{p_name_char, p_name_grammar};
#[cfg(verus_only)]
use crate::params::*;
#[cfg(verus_only)]
use crate::references::p_char_ref;
#[cfg(verus_only)]
use crate::references::{p_pe_reference, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

// --- Replacement texts ------------------------------------------------------------------------

/// The replacement text of the inside `u` of an entity value is unique and no longer than `u`.
pub proof fn lemma_rt_unique(u: Seq<u32>, r1: Seq<u32>, r2: Seq<u32>)
    requires
        in_t_star(rt_item(), u, r1),
        in_t_star(rt_item(), u, r2),
    ensures
        r1 == r2,
        r1.len() <= u.len(),
    decreases u.len(),
{
    hide(rt_item);
    hide(p_entity_value);
    hide(p_markupdecl);
    if u.len() > 0 {
        assert(u.subrange(0, u.len() as int) =~= u);
        let (k1, o1) = lemma_t_star_first(rt_item(), u, 0, r1);
        let (k2, o2) = lemma_t_star_first(rt_item(), u, 0, r2);
        let t1 = u.subrange(0, k1);
        let t2 = u.subrange(0, k2);
        lemma_rt_piece(t1, o1);
        lemma_rt_piece(t2, o2);
        assert(t1[0] == u[0] && t2[0] == u[0]);
        if u[0] == 0x26 {
            if k1 < k2 {
                assert(t1[t1.len() - 1] == u[k1 - 1]);
                assert(t2[k1 - 1] == u[k1 - 1]);
            }
            if k2 < k1 {
                assert(t2[t2.len() - 1] == u[k2 - 1]);
                assert(t1[k2 - 1] == u[k2 - 1]);
            }
        }
        assert(k1 == k2);
        assert(t1 == t2);
        assert(o1 == o2);
        let rest = u.subrange(k1, u.len() as int);
        lemma_rt_unique(rest, r1.subrange(o1.len() as int, r1.len() as int), r2.subrange(o1.len() as int, r2.len() as int));
        assert(r1 =~= o1 + r1.subrange(o1.len() as int, r1.len() as int));
        assert(r2 =~= o1 + r2.subrange(o1.len() as int, r2.len() as int));
    }
}

/// A replacement text is shorter than its entity value by two at least.
pub proof fn lemma_rt_len(v: Seq<u32>, r: Seq<u32>)
    requires
        replacement_text(v, r),
    ensures
        r.len() + 2 <= v.len(),
{
    let u = v.subrange(1, v.len() - 1);
    lemma_rt_unique(u, r, r);
}

// --- Internal parameter-entity declarations ---------------------------------------------------

/// `d` is a [72] `PEDecl` of the name `n` whose [9] `EntityValue` has the replacement text `r`.
pub open spec fn ipd(d: Seq<u32>, n: Seq<u32>, r: Seq<u32>) -> bool {
    p_name_grammar()(n) && pe_decl_def(n, def_rt(r))(d)
}

/// `d` is an internal parameter-entity declaration with a replacement text.
pub open spec fn ipd_of(d: Seq<u32>) -> bool {
    exists|n: Seq<u32>, r: Seq<u32>| #[trigger] ipd(d, n, r)
}

/// The name `d` declares.
pub open spec fn ipd_name(d: Seq<u32>) -> Seq<u32> {
    (choose|n: Seq<u32>, r: Seq<u32>| #[trigger] ipd(d, n, r)).0
}

/// The replacement text of `d`'s value.
pub open spec fn ipd_rt(d: Seq<u32>) -> Seq<u32> {
    (choose|n: Seq<u32>, r: Seq<u32>| #[trigger] ipd(d, n, r)).1
}

/// `d` alone, as the text after position 0 of itself.
proof fn lemma_ipd_whole(d: Seq<u32>, n: Seq<u32>, r: Seq<u32>)
    requires
        ipd(d, n, r),
    ensures
        cat(pe_decl_def(n, def_rt(r)), any_text())(d.subrange(0, d.len() as int)),
{
    assert(d.subrange(0, d.len() as int) =~= d);
    let y = d.subrange(0, d.len() as int);
    assert(y.subrange(0, y.len() as int) =~= d);
    assert(any_text()(y.subrange(y.len() as int, y.len() as int)));
}

/// A declaration is at least 16 characters longer than its replacement text.
pub proof fn lemma_ipd_len(d: Seq<u32>, n: Seq<u32>, r: Seq<u32>)
    requires
        ipd(d, n, r),
    ensures
        d.len() >= r.len() + 16,
{
    reveal_strlit("%");
    reveal_strlit(">");
    lemma_ipd_whole(d, n, r);
    let ps = lemma_pdd_split(d, 0, n, def_rt(r));
    let (p, q, o2, o3, vs, e5, e) = ps;
    lemma_s_run(d, 8, p);
    lemma_s_run(d, q, o2);
    lemma_s_run(d, o3, vs);
    assert(d.subrange(p, q).len() == 1);
    assert(d.subrange(o2, o3).len() == n.len());
    lemma_name_grammar(n);
    lemma_rt_len(d.subrange(vs, e5), r);
    let m = crate::interp::entities::lemma_mid(opt(crate::common::p_s()), lit(str(">")), d, e5, e);
    assert(d.subrange(m, e).len() == 1);
}

/// The positions of a `PEDecl` up to its name do not depend on the name's length.
proof fn lemma_pdd_prefix_unique(x: Seq<u32>, i: int, l1: int, l2: int, p: int, o2: int, vs: int, p2: int, o22: int, vs2: int)
    requires
        pdd_positions(x, i, l1, p, o2, vs),
        pdd_positions(x, i, l2, p2, o22, vs2),
    ensures
        p == p2,
        o2 == o22,
{
    if p2 < p {
        assert(space()(x[p2]));
    }
    if p2 > p {
        assert(space()(x[p]));
    }
    if o22 < o2 {
        assert(!space()(x[o22]));
    }
    if o22 > o2 {
        assert(space()(x[o2]));
    }
}

/// Two names at the same position, each followed by white space, are equal.
proof fn lemma_names_at(d: Seq<u32>, o2: int, n1: Seq<u32>, n2: Seq<u32>)
    requires
        0 <= o2,
        o2 + n1.len() < d.len(),
        o2 + n2.len() < d.len(),
        d.subrange(o2, o2 + n1.len()) == n1,
        d.subrange(o2, o2 + n2.len()) == n2,
        space()(d[o2 + n1.len()]),
        space()(d[o2 + n2.len()]),
        p_name_grammar()(n1),
        p_name_grammar()(n2),
    ensures
        n1 == n2,
{
    lemma_name_grammar(n1);
    lemma_name_grammar(n2);
    if n1.len() < n2.len() {
        let q = o2 + n1.len();
        assert(d.subrange(o2, o2 + n2.len())[n1.len() as int] == d[q]);
        if n1.len() == 0 {
        } else {
            assert(p_name_char(n2[n1.len() as int]));
        }
    }
    if n2.len() < n1.len() {
        let q = o2 + n2.len();
        assert(d.subrange(o2, o2 + n1.len())[n2.len() as int] == d[q]);
        if n2.len() == 0 {
        } else {
            assert(p_name_char(n1[n2.len() as int]));
        }
    }
    assert(n1 =~= n2);
}

/// Two entity values at the same position are the same.
proof fn lemma_values_at(d: Seq<u32>, vs: int, e1: int, e2: int)
    requires
        0 <= vs <= e1 <= d.len(),
        vs <= e2 <= d.len(),
        p_entity_value()(d.subrange(vs, e1)),
        p_entity_value()(d.subrange(vs, e2)),
    ensures
        e1 == e2,
{
    let v1 = d.subrange(vs, e1);
    let v2 = d.subrange(vs, e2);
    lemma_ev_shape(v1);
    lemma_ev_shape(v2);
    assert(v1[0] == d[vs] && v2[0] == d[vs]);
    if e1 < e2 {
        assert(v1[v1.len() - 1] == d[e1 - 1]);
        assert(v2[e1 - 1 - vs] == d[e1 - 1]);
    }
    if e2 < e1 {
        assert(v2[v2.len() - 1] == d[e2 - 1]);
        assert(v1[e2 - 1 - vs] == d[e2 - 1]);
    }
}

/// The name and the replacement text of a declaration are unique.
pub proof fn lemma_ipd_unique(d: Seq<u32>, n1: Seq<u32>, r1: Seq<u32>, n2: Seq<u32>, r2: Seq<u32>)
    requires
        ipd(d, n1, r1),
        ipd(d, n2, r2),
    ensures
        n1 == n2,
        r1 == r2,
{
    hide(pe_decl_def);
    hide(any_text);
    lemma_ipd_whole(d, n1, r1);
    lemma_ipd_whole(d, n2, r2);
    let e1 = lemma_pdd_extent(d, 0, n1, def_rt(r1));
    let e2 = lemma_pdd_extent(d, 0, n2, def_rt(r2));
    lemma_pdd_prefix_unique(d, 0, n1.len() as int, n2.len() as int, e1.0, e1.1, e1.2, e2.0, e2.1, e2.2);
    lemma_names_at(d, e1.1, n1, n2);
    lemma_pdd_positions_unique(d, 0, n1.len() as int, e1.0, e1.1, e1.2, e2.0, e2.1, e2.2);
    let vs = e1.2;
    assert(replacement_text(d.subrange(vs, e1.3), r1));
    assert(replacement_text(d.subrange(vs, e2.3), r2));
    lemma_values_at(d, vs, e1.3, e2.3);
    let v = d.subrange(vs, e1.3);
    lemma_rt_unique(v.subrange(1, v.len() - 1), r1, r2);
}

/// `ipd_name` and `ipd_rt` of a declaration are its name and replacement text.
pub proof fn lemma_ipd_choose(d: Seq<u32>, n: Seq<u32>, r: Seq<u32>)
    requires
        ipd(d, n, r),
    ensures
        ipd_of(d),
        ipd_name(d) == n,
        ipd_rt(d) == r,
        ipd(d, ipd_name(d), ipd_rt(d)),
        d.len() >= ipd_rt(d).len() + 16,
{
    assert(ipd_of(d));
    let (n2, r2) = choose|n2: Seq<u32>, r2: Seq<u32>| #[trigger] ipd(d, n2, r2);
    lemma_ipd_unique(d, n, r, n2, r2);
    lemma_ipd_len(d, n, r);
}

// --- The family of declarations of a text -----------------------------------------------------

/// The internal parameter-entity declarations among the items of `t` (`first_item`) and, for
/// each, among the items of its replacement text, and so on.
pub open spec fn fam(t: Seq<u32>) -> Set<Seq<u32>>
    decreases t.len(),
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        Set::empty()
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            Set::empty()
        } else {
            let it = t.subrange(0, i);
            let rest = fam(t.subrange(i, t.len() as int));
            if ipd_of(it) && ipd_rt(it).len() < it.len() {
                rest.insert(it).union(fam(ipd_rt(it)))
            } else {
                rest
            }
        }
    }
}

/// `fam(t)` has at most `t.len() / 16` members (every `Set` is finite).
pub proof fn lemma_fam_card(t: Seq<u32>)
    ensures
        16 * fam(t).len() <= t.len(),
    decreases t.len(),
{
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            let rt = t.subrange(i, t.len() as int);
            lemma_fam_card(rt);
            if ipd_of(it) && ipd_rt(it).len() < it.len() {
                let (n, r) = choose|n: Seq<u32>, r: Seq<u32>| #[trigger] ipd(it, n, r);
                lemma_ipd_choose(it, n, r);
                lemma_fam_card(ipd_rt(it));
                let a = fam(rt).insert(it);
                vstd::set_lib::lemma_len_union(a, fam(ipd_rt(it)));
                assert(a.len() <= fam(rt).len() + 1);
            }
        }
    }
}

/// An item of `t` that is an internal parameter-entity declaration is in `fam(t)`, and so are
/// the members of the rest's family.
pub proof fn lemma_fam_step(t: Seq<u32>)
    requires
        t.len() > 0,
        wfc_pes_in_internal_subset()(t),
        1 <= first_item(t) <= t.len(),
    ensures
        ipd_of(t.subrange(0, first_item(t))) ==> fam(t).contains(t.subrange(0, first_item(t))),
        fam(t.subrange(first_item(t), t.len() as int)).subset_of(fam(t)),
{
    let it = t.subrange(0, first_item(t));
    if ipd_of(it) {
        let (n, r) = choose|n: Seq<u32>, r: Seq<u32>| #[trigger] ipd(it, n, r);
        lemma_ipd_choose(it, n, r);
    }
}

/// The family is closed: a member's replacement text has its family inside it.
pub proof fn lemma_fam_closed(t: Seq<u32>, d: Seq<u32>)
    requires
        fam(t).contains(d),
    ensures
        ipd_of(d),
        fam(ipd_rt(d)).subset_of(fam(t)),
    decreases t.len(),
{
    let i = first_item(t);
    let it = t.subrange(0, i);
    let rest = t.subrange(i, t.len() as int);
    if fam(rest).contains(d) {
        lemma_fam_closed(rest, d);
    } else if d == it {
    } else {
        lemma_fam_closed(ipd_rt(it), d);
    }
}

// --- Inclusions -----------------------------------------------------------------------------

/// Every string of `a` is one of `b`.
pub open spec fn sub(a: Lang, b: Lang) -> bool {
    forall|t: Seq<u32>| #[trigger] a(t) ==> b(t)
}

pub proof fn lemma_sub_cat(a1: Lang, a2: Lang, b1: Lang, b2: Lang)
    requires
        sub(a1, a2),
        sub(b1, b2),
    ensures
        sub(cat(a1, b1), cat(a2, b2)),
{
    assert forall|t: Seq<u32>| #[trigger] cat(a1, b1)(t) implies cat(a2, b2)(t) by {
        let i = choose|i: int| 0 <= i <= t.len() && a1(t.subrange(0, i)) && b1(t.subrange(i, t.len() as int));
        assert(a2(t.subrange(0, i)) && b2(t.subrange(i, t.len() as int)));
    }
}

proof fn lemma_sub_star_at(a: Lang, b: Lang, t: Seq<u32>)
    requires
        sub(a, b),
        in_star(a, t),
    ensures
        in_star(b, t),
    decreases t.len(),
{
    if t.len() > 0 {
        let i = choose|i: int| 1 <= i <= t.len() && #[trigger] a(t.subrange(0, i)) && in_star(a, t.subrange(i, t.len() as int));
        lemma_sub_star_at(a, b, t.subrange(i, t.len() as int));
        assert(b(t.subrange(0, i)));
    }
}

pub proof fn lemma_sub_star(a: Lang, b: Lang)
    requires
        sub(a, b),
    ensures
        sub(star(a), star(b)),
{
    assert forall|t: Seq<u32>| #[trigger] star(a)(t) implies star(b)(t) by {
        lemma_sub_star_at(a, b, t);
    }
}

/// A [72] `PEDecl` of a name with its `PEDef` in any language is a [29] `markupdecl`.
pub proof fn lemma_pdd_markupdecl(d: Seq<u32>, n: Seq<u32>, def: Lang)
    requires
        p_name_grammar()(n),
        pe_decl_def(n, def)(d),
    ensures
        p_markupdecl()(d),
        p_pe_decl()(d),
{
    let t7 = cat(opt(p_s()), lit(str(">")));
    assert(sub(lit(n), p_name_grammar()));
    assert(sub(pe_def_and(def), p_pe_def()));
    assert(sub(t7, t7));
    assert(sub(p_s(), p_s()));
    assert(sub(lit(str("%")), lit(str("%"))));
    assert(sub(lit(str("<!ENTITY")), lit(str("<!ENTITY"))));
    lemma_sub_cat(pe_def_and(def), p_pe_def(), t7, t7);
    lemma_sub_cat(p_s(), p_s(), cat(pe_def_and(def), t7), cat(p_pe_def(), t7));
    lemma_sub_cat(lit(n), p_name_grammar(), cat(p_s(), cat(pe_def_and(def), t7)), cat(p_s(), cat(p_pe_def(), t7)));
    let a1 = cat(lit(n), cat(p_s(), cat(pe_def_and(def), t7)));
    let b1 = cat(p_name_grammar(), cat(p_s(), cat(p_pe_def(), t7)));
    lemma_sub_cat(p_s(), p_s(), a1, b1);
    lemma_sub_cat(lit(str("%")), lit(str("%")), cat(p_s(), a1), cat(p_s(), b1));
    lemma_sub_cat(p_s(), p_s(), cat(lit(str("%")), cat(p_s(), a1)), cat(lit(str("%")), cat(p_s(), b1)));
    lemma_sub_cat(
        lit(str("<!ENTITY")),
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), a1))),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), b1))),
    );
    assert(p_pe_decl()(d));
}

/// A [29] `markupdecl` without parameter-entity references is a [29] `markupdecl`.
pub proof fn lemma_markupdecl_without_pe(t: Seq<u32>)
    requires
        markupdecl_without_pe()(t),
    ensures
        p_markupdecl()(t),
{
    let rq = alt(p_pe_reference(), p_reference());
    let dq1 = alt(class(entity_value_char_dquote()), p_reference());
    let dq2 = alt(class(entity_value_char_dquote()), rq);
    let sq1 = alt(class(entity_value_char_squote()), p_reference());
    let sq2 = alt(class(entity_value_char_squote()), rq);
    assert(sub(dq1, dq2));
    assert(sub(sq1, sq2));
    lemma_sub_star(dq1, dq2);
    lemma_sub_star(sq1, sq2);
    let q = lit(str("\""));
    let a = lit(str("'"));
    assert(sub(q, q));
    assert(sub(a, a));
    lemma_sub_cat(star(dq1), star(dq2), q, q);
    lemma_sub_cat(q, q, cat(star(dq1), q), cat(star(dq2), q));
    lemma_sub_cat(star(sq1), star(sq2), a, a);
    lemma_sub_cat(a, a, cat(star(sq1), a), cat(star(sq2), a));
    assert(sub(entity_value_without_pe(), p_entity_value()));
    let ev1 = entity_value_without_pe();
    let ev2 = p_entity_value();
    let t7 = cat(opt(p_s()), lit(str(">")));
    let ext = cat(p_external_id(), opt(p_ndata_decl()));
    assert(sub(t7, t7));
    assert(sub(p_s(), p_s()));
    assert(sub(p_name_grammar(), p_name_grammar()));
    assert(sub(entity_def_with(ev1), entity_def_with(ev2)));
    assert(sub(pe_def_with(ev1), pe_def_with(ev2)));
    lemma_sub_cat(entity_def_with(ev1), entity_def_with(ev2), t7, t7);
    lemma_sub_cat(p_s(), p_s(), cat(entity_def_with(ev1), t7), cat(entity_def_with(ev2), t7));
    lemma_sub_cat(p_name_grammar(), p_name_grammar(), cat(p_s(), cat(entity_def_with(ev1), t7)), cat(p_s(), cat(entity_def_with(ev2), t7)));
    let g1 = cat(p_name_grammar(), cat(p_s(), cat(entity_def_with(ev1), t7)));
    let g2 = cat(p_name_grammar(), cat(p_s(), cat(entity_def_with(ev2), t7)));
    lemma_sub_cat(p_s(), p_s(), g1, g2);
    assert(sub(lit(str("<!ENTITY")), lit(str("<!ENTITY"))));
    lemma_sub_cat(lit(str("<!ENTITY")), lit(str("<!ENTITY")), cat(p_s(), g1), cat(p_s(), g2));
    lemma_sub_cat(pe_def_with(ev1), pe_def_with(ev2), t7, t7);
    lemma_sub_cat(p_s(), p_s(), cat(pe_def_with(ev1), t7), cat(pe_def_with(ev2), t7));
    lemma_sub_cat(p_name_grammar(), p_name_grammar(), cat(p_s(), cat(pe_def_with(ev1), t7)), cat(p_s(), cat(pe_def_with(ev2), t7)));
    let h1 = cat(p_name_grammar(), cat(p_s(), cat(pe_def_with(ev1), t7)));
    let h2 = cat(p_name_grammar(), cat(p_s(), cat(pe_def_with(ev2), t7)));
    lemma_sub_cat(p_s(), p_s(), h1, h2);
    assert(sub(lit(str("%")), lit(str("%"))));
    lemma_sub_cat(lit(str("%")), lit(str("%")), cat(p_s(), h1), cat(p_s(), h2));
    lemma_sub_cat(p_s(), p_s(), cat(lit(str("%")), cat(p_s(), h1)), cat(lit(str("%")), cat(p_s(), h2)));
    lemma_sub_cat(
        lit(str("<!ENTITY")),
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), h1))),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), h2))),
    );
    crate::interp::entity_decl::lemma_entity_decl_with();
    assert(sub(entity_decl_with(ev1), entity_decl_with(ev2)));
}

// --- Outputs made of atoms ----------------------------------------------------------------------

/// Every internal parameter-entity declaration among the atoms `b` of `o` is in `f`.
pub open spec fn atoms_in(o: Seq<u32>, b: Seq<int>, f: Set<Seq<u32>>) -> bool {
    forall|k: int| 0 <= k < b.len() - 1 && #[trigger] ipd_of(o.subrange(b[k], b[k + 1])) ==> f.contains(o.subrange(b[k], b[k + 1]))
}

/// `o` splits into atoms, declarations or white space, and its internal parameter-entity
/// declarations are in `f`.
pub open spec fn good(o: Seq<u32>, f: Set<Seq<u32>>) -> bool {
    exists|b: Seq<int>| #[trigger] atoms_ok(o, b) && atoms_in(o, b, f)
}

pub proof fn lemma_good_empty(f: Set<Seq<u32>>)
    ensures
        good(Seq::empty(), f),
{
    reveal(atoms_ok);
    let b = seq![0int];
    assert(atoms_ok(Seq::<u32>::empty(), b));
}

/// One atom.
pub proof fn lemma_good_atom(t: Seq<u32>, f: Set<Seq<u32>>)
    requires
        p_markupdecl()(t) || space_atom(t, 0, t.len() as int),
        ipd_of(t) ==> f.contains(t),
    ensures
        good(t, f),
{
    reveal(atoms_ok);
    let b = seq![0int, t.len() as int];
    if p_markupdecl()(t) {
        lemma_markupdecl_lt(t);
    }
    assert(t.subrange(0, t.len() as int) =~= t);
    assert(atoms_ok(t, b));
    assert(atoms_in(t, b, f));
}

/// A string that is not at least 16 characters is no internal parameter-entity declaration.
pub proof fn lemma_short_not_ipd(t: Seq<u32>)
    requires
        t.len() < 16,
    ensures
        !ipd_of(t),
{
    if ipd_of(t) {
        let (n, r) = choose|n: Seq<u32>, r: Seq<u32>| #[trigger] ipd(t, n, r);
        lemma_ipd_len(t, n, r);
    }
}

/// One space.
pub proof fn lemma_good_space(f: Set<Seq<u32>>)
    ensures
        good(seq![0x20u32], f),
{
    lemma_short_not_ipd(seq![0x20u32]);
    lemma_good_atom(seq![0x20u32], f);
}

/// Two outputs one after the other.
pub proof fn lemma_good_cat(a: Seq<u32>, c: Seq<u32>, f: Set<Seq<u32>>)
    requires
        good(a, f),
        good(c, f),
    ensures
        good(a + c, f),
{
    hide(p_markupdecl);
    hide(ipd_of);
    let b1 = choose|b: Seq<int>| #[trigger] atoms_ok(a, b) && atoms_in(a, b, f);
    let b2 = choose|b: Seq<int>| #[trigger] atoms_ok(c, b) && atoms_in(c, b, f);
    lemma_atom(a, b1, 0);
    lemma_atom(c, b2, 0);
    let n1 = b1.len() as int;
    let al = a.len() as int;
    let bb = Seq::new((n1 + b2.len() - 1) as nat, |k: int| if k < n1 { b1[k] } else { al + b2[k - n1 + 1] });
    let x = a + c;
    reveal(atoms_ok);
    assert forall|k: int| 0 <= k < bb.len() - 1 implies #[trigger] bb[k] < bb[k + 1] && (p_markupdecl()(x.subrange(bb[k], bb[k + 1])) || space_atom(x, bb[k], bb[k + 1]))
        && (ipd_of(x.subrange(bb[k], bb[k + 1])) ==> f.contains(x.subrange(bb[k], bb[k + 1]))) by {
        if k + 1 < n1 {
            lemma_atom(a, b1, k);
            lemma_atom_bounds(a, b1, k + 1);
            lemma_atom_bounds(a, b1, k);
            assert(x.subrange(bb[k], bb[k + 1]) =~= a.subrange(b1[k], b1[k + 1]));
            if space_atom(a, b1[k], b1[k + 1]) {
                assert forall|q: int| bb[k] <= q < bb[k + 1] implies space()(#[trigger] x[q]) by {
                    assert(x[q] == a[q]);
                }
            }
        } else {
            let j = k - n1 + 1;
            lemma_atom(c, b2, j);
            lemma_atom_bounds(c, b2, j + 1);
            lemma_atom_bounds(c, b2, j);
            assert(bb[k] == al + b2[j]);
            assert(bb[k + 1] == al + b2[j + 1]);
            assert(x.subrange(bb[k], bb[k + 1]) =~= c.subrange(b2[j], b2[j + 1]));
            if space_atom(c, b2[j], b2[j + 1]) {
                assert forall|q: int| bb[k] <= q < bb[k + 1] implies space()(#[trigger] x[q]) by {
                    assert(x[q] == c[q - al]);
                }
            }
        }
    }
    assert(atoms_ok(x, bb));
    assert(atoms_in(x, bb, f));
}

// --- The stack ---------------------------------------------------------------------------------

/// Some member of `f` declares `n`.
pub open spec fn named_in(f: Set<Seq<u32>>, n: Seq<u32>) -> bool {
    exists|d: Seq<u32>| #[trigger] f.contains(d) && ipd_of(d) && ipd_name(d) == n
}

/// The parameter entities being included are distinct, each declared by a member of `f`.
pub open spec fn stack_ok(stack: Seq<Seq<u32>>, f: Set<Seq<u32>>) -> bool {
    &&& stack.no_duplicates()
    &&& forall|j: int| 0 <= j < stack.len() ==> named_in(f, #[trigger] stack[j])
}

/// The stack is no longer than `f`.
pub proof fn lemma_stack_card(stack: Seq<Seq<u32>>, f: Set<Seq<u32>>)
    requires
        stack_ok(stack, f),
    ensures
        stack.len() <= f.len(),
{
    broadcast use vstd::seq_lib::group_seq_lib_default;
    let ds = Seq::new(stack.len(), |j: int| choose|d: Seq<u32>| #[trigger] f.contains(d) && ipd_of(d) && ipd_name(d) == stack[j]);
    assert forall|j: int| 0 <= j < ds.len() implies f.contains(#[trigger] ds[j]) && ipd_name(ds[j]) == stack[j] by {
        assert(named_in(f, stack[j]));
    }
    assert(ds.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < ds.len() && 0 <= j < ds.len() && i != j implies ds[i] != ds[j] by {
            assert(ipd_name(ds[i]) == stack[i]);
            assert(ipd_name(ds[j]) == stack[j]);
        }
    }
    ds.unique_seq_to_set();
    assert(ds.to_set().subset_of(f));
    vstd::set_lib::lemma_len_subset(ds.to_set(), f);
}

// --- The binding declaration ---------------------------------------------------------------------

/// The binding declaration of an internal parameter entity, in a good output, is one of its
/// atoms, so it is in `f`.
pub proof fn lemma_binding_in(pre: Seq<u32>, n: Seq<u32>, r: Seq<u32>, f: Set<Seq<u32>>) -> (d: Seq<u32>)
    requires
        good(pre, f),
        pe_rt_of(pre, n, r),
    ensures
        f.contains(d),
        ipd(d, n, r),
        ipd_name(d) == n,
        ipd_rt(d) == r,
{
    let b = choose|b: Seq<int>| #[trigger] atoms_ok(pre, b) && atoms_in(pre, b, f);
    assert(pe_rt_of(pre, n, r) == pe_binds(pre, n, def_rt(r)));
    let p = pe_first(pre, n);
    assert(pe_decl_at(pre, n, p, def_rt(r)));
    let e = lemma_mid(pe_decl_def(n, def_rt(r)), any_text(), pre, p, pre.len() as int);
    let d = pre.subrange(p, e);
    lemma_pdd_markupdecl(d, n, def_rt(r));
    lemma_aligned(pre, b, p, e);
    let k = choose|k: int| 0 <= k && k + 1 < b.len() && b[k] == p && #[trigger] b[k + 1] == e;
    lemma_ipd_choose(d, n, r);
    assert(ipd_of(pre.subrange(b[k], b[k + 1])));
    d
}

// --- The first item ----------------------------------------------------------------------------

proof fn lemma_least_split(t: Seq<u32>, i: int) -> (m: int)
    requires
        item_split(t, i),
    ensures
        item_split(t, m),
        forall|j: int| 1 <= j < m ==> !#[trigger] item_split(t, j),
    decreases i,
{
    if exists|j: int| 1 <= j < i && #[trigger] item_split(t, j) {
        let j = choose|j: int| 1 <= j < i && #[trigger] item_split(t, j);
        lemma_least_split(t, j)
    } else {
        i
    }
}

/// A non-empty text in `wfc_pes_in_internal_subset` has its first item (`first_item`).
pub proof fn lemma_first_item_ok(t: Seq<u32>)
    requires
        t.len() > 0,
        wfc_pes_in_internal_subset()(t),
    ensures
        item_split(t, first_item(t)),
        1 <= first_item(t) <= t.len(),
{
    lemma_has_split(t);
    let i = choose|i: int| #[trigger] item_split(t, i);
    let m = lemma_least_split(t, i);
    assert(item_split(t, m) && forall|j: int| 1 <= j < m ==> !#[trigger] item_split(t, j));
}

// --- The reading never runs out ----------------------------------------------------------------

/// Every member of `f` has the family of its replacement text inside `f`.
pub open spec fn closed(f: Set<Seq<u32>>) -> bool {
    forall|d: Seq<u32>| #[trigger] f.contains(d) ==> fam(ipd_rt(d)).subset_of(f)
}

/// The state of the reading: the output so far is good, the stack is no longer than `f`, and
/// the fuel and the stack together exceed `f`.
pub open spec fn st_ok(f: Set<Seq<u32>>, pre: Seq<u32>, stack: Seq<Seq<u32>>, fuel: nat) -> bool {
    &&& closed(f)
    &&& good(pre, f)
    &&& stack_ok(stack, f)
    &&& fuel + stack.len() > f.len()
}

/// Reading an item does not run out of fuel, and emits a good output.
pub proof fn lemma_item_fuel(fuel: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>, f: Set<Seq<u32>>)
    requires
        st_ok(f, pre, stack, fuel),
        item()(it),
        ipd_of(it) ==> f.contains(it),
    ensures
        match read_item(fuel, sa, pre, own, cut, stack, it) {
            Read::Ok(o, _) => good(o, f),
            Read::Fuel => false,
            _ => true,
        },
    decreases fuel, it.len(), 0nat,
{
    hide(p_markupdecl);
    hide(fam);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    hide(good);
    hide(wfc_pes_in_internal_subset);
    hide(pe_decl_def);
    reveal_strlit(" ");
    assert(str(" ") =~= seq![0x20u32]);
    lemma_good_space(f);
    lemma_good_empty(f);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && stack.len() == 0 && !pe_binds(own, n, p_pe_def()) {
        } else if exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            assert(pe_rt_of(pre, n, r));
            let d = lemma_binding_in(pre, n, r, f);
            if fuel == 0 {
                lemma_stack_card(stack, f);
            } else if stack.contains(n) {
            } else if !wfc_pes_in_internal_subset()(r) {
            } else {
                let st2 = stack.push(n);
                assert(stack_ok(st2, f)) by {
                    assert forall|j: int| 0 <= j < st2.len() implies named_in(f, #[trigger] st2[j]) by {
                        if j < stack.len() {
                            assert(st2[j] == stack[j]);
                        } else {
                            assert(f.contains(d) && ipd_of(d) && ipd_name(d) == n);
                        }
                    }
                    assert forall|i: int, j: int| 0 <= i < st2.len() && 0 <= j < st2.len() && i != j implies st2[i] != st2[j] by {
                        if i < stack.len() && j < stack.len() {
                        } else if i < stack.len() {
                            assert(stack[i] == st2[i]);
                        } else if j < stack.len() {
                            assert(stack[j] == st2[j]);
                        }
                    }
                }
                assert(fam(r).subset_of(f));
                lemma_good_cat(pre, str(" "), f);
                lemma_text_fuel((fuel - 1) as nat, sa, pre + str(" "), own, cut, st2, r, f);
                match read_text((fuel - 1) as nat, sa, pre + str(" "), own, cut, st2, r) {
                    Read::Ok(o, c) => {
                        lemma_good_cat(str(" "), o, f);
                        lemma_good_cat(str(" ") + o, str(" "), f);
                    },
                    _ => {},
                }
            }
        } else {
        }
    } else if cut && entity_or_attlist_decl()(it) {
    } else {
        if markupdecl_without_pe()(it) {
            lemma_markupdecl_without_pe(it);
        } else if p_s()(it) {
            crate::interp::grammar::lemma_plus_class(space(), it);
        } else {
            lemma_ref_name(it);
        }
        lemma_good_atom(it, f);
    }
}

/// Reading a text does not run out of fuel, and emits a good output.
pub proof fn lemma_text_fuel(fuel: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>, f: Set<Seq<u32>>)
    requires
        st_ok(f, pre, stack, fuel),
        fam(t).subset_of(f),
    ensures
        match read_text(fuel, sa, pre, own, cut, stack, t) {
            Read::Ok(o, _) => good(o, f),
            Read::Fuel => false,
            _ => true,
        },
    decreases fuel, t.len(), 1nat,
{
    lemma_good_empty(f);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        lemma_first_item_ok(t);
        lemma_fam_step(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        lemma_text_step(fuel, sa, pre, own, cut, stack, t, 0, i);
        lemma_item_fuel(fuel, sa, pre, own, cut, stack, it, f);
        match read_item(fuel, sa, pre, own, cut, stack, it) {
            Read::Ok(o1, c1) => {
                lemma_good_cat(pre, o1, f);
                lemma_text_fuel(fuel, sa, pre + o1, own_after(stack, own, it), c1, stack, rest, f);
                match read_text(fuel, sa, pre + o1, own_after(stack, own, it), c1, stack, rest) {
                    Read::Ok(o2, c2) => {
                        lemma_good_cat(o1, o2, f);
                    },
                    _ => {},
                }
            },
            _ => {},
        }
    }
}

/// Reading the internal subset `x` with fuel `x.len()` never runs out, so that reading is
/// `dtd_read` (decision 0007, the bound on the reading's fuel).
pub proof fn lemma_dtd_read_fuel(sa: bool, x: Seq<u32>)
    ensures
        !(dtd_read_at(x.len() as nat, sa, x) is Fuel),
        dtd_read(sa, x) == dtd_read_at(x.len() as nat, sa, x),
{
    let f = fam(x);
    lemma_fam_card(x);
    assert forall|d: Seq<u32>| #[trigger] f.contains(d) implies fam(ipd_rt(d)).subset_of(f) by {
        lemma_fam_closed(x, d);
    }
    if x.len() > 0 {
        lemma_good_empty(f);
        assert(stack_ok(Seq::<Seq<u32>>::empty(), f));
        lemma_text_fuel(x.len() as nat, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x, f);
    }
    lemma_dtd_read_at(sa, x, x.len() as nat);
}

} // verus!
