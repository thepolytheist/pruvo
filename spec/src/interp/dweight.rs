//! The defaulted attributes of the raw tree against the budget, and the weight of the whole tree
//! (decision 0022, fact 3; the first half of T4c, decision 0017).
//!
//! A defaulted attribute weighs its name, its normalized value and one; the tree's size measure
//! charges each default applied its value as written, the size of its references' measures and
//! one (ledger 0061), and its name (ledger 0062). So the defaults of every start event weigh at
//! most the default measure of its names (`lemma_names_dm_w`), and those of the tree at most its
//! defaults' measure (`lemma_ev_dm`), which `treetags::lemma_tree_measures_names` counts in the
//! tree's measures. With `interp::wsim` for the rest of the tree, **`lemma_tree_weight`**: a
//! document within budget, whose tree is within the size limit, has a tree whose events weigh at
//! most three times its text and its budget's size.

#[cfg(verus_only)]
use crate::defaults::{
    att_default_measure, att_default_of, default_measure, has_default, tree_measures,
};
#[cfg(verus_only)]
use crate::expansion::{
    Budget, ExpansionResult, att_value_t, combine_doc, combine_measures, doc_measures, dtd_measure,
    measure_at, measures_of, name_leaf, nothing, over, spec_expansion_result,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::content::{Event, ser_node};
#[cfg(verus_only)]
use crate::interp::namespaces::ev_all;
#[cfg(verus_only)]
use crate::interp::refscan::RefT;
#[cfg(verus_only)]
use crate::interp::treenames::ta_ev;
#[cfg(verus_only)]
use crate::interp::treetags::{
    ev_names, names_dm, names_measure, ndm_body, nn, ser_seq, spec_names,
};
#[cfg(verus_only)]
use crate::interp::treeweight::{lemma_collapse_len, lemma_value_bound};
#[cfg(verus_only)]
use crate::interp::wsim::{dfw, esum, lemma_tree_w, lemma_tw_one, waf, wdf};
#[cfg(verus_only)]
use crate::model::Limit;
#[cfg(verus_only)]
use crate::normalize::{att_collapse, att_norm, att_type_of, att_value_norm, le_norm};
#[cfg(verus_only)]
use crate::outcome::tree_exceeds;
#[cfg(verus_only)]
use crate::params::{ReadB, doc_standalone, dtd_read_b, dtd_roots, dtd_text};
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

/// **One defaulted attribute weighs at most what applying its default is charged.**
proof fn lemma_dflt_one(ctx: TreeCtx, n: Seq<u32>, at: RawAttribute, k: int) -> (m: (nat, nat, nat))
    requires
        defaulted_att(ctx, n, at.name, k, at),
    ensures
        att_default_measure(ctx.sa, ctx.x0, n, at.name, m),
        at.name.len() + at.value.len() + 1 <= m.2,
{
    let rs = dtd_roots(ctx.sa, ctx.x0);
    let (v, t) = choose|v: Seq<u32>, t: Seq<u32>|
        #![trigger att_default_of(ctx.sa, ctx.x0, n, at.name, k, v), att_type_of(ctx.sa, ctx.x0, n, at.name, t)]
        att_default_of(ctx.sa, ctx.x0, n, at.name, k, v) && att_type_of(ctx.sa, ctx.x0, n, at.name, t) && att_norm(rs[k].0, t, v, at.value);
    let y = rs[k].0;
    let u = choose|u: Seq<u32>| #[trigger] att_value_norm(y, v, u) && at.value == if t == str("CDATA") {
        u
    } else {
        att_collapse(u)
    };
    lemma_collapse_len(u);
    let np = nothing::<RefT>();
    crate::interp::refscan::lemma_att_value_refs_scan();
    assert(np == crate::interp::refscan::np());
    let ns = crate::interp::refscan::scan(false, crate::interp::refscan::Sc::Tag, v).1;
    assert(att_value_t(np, np, name_leaf(true))(v, ns));
    let (f, ms) = lemma_value_bound(y, v, u, ns);
    let mm = combine_measures(ms);
    assert(measures_of(measure_at(y, f), ns, mm));
    let dm = (mm.0, mm.1, (v.len() - 2) as nat + mm.2 + 1);
    assert(default_measure(rs[k], v, dm));
    let m = (dm.0, dm.1, dm.2 + at.name.len());
    assert(att_default_measure(ctx.sa, ctx.x0, n, at.name, m));
    m
}

/// The attributes `ats[mm..]` are defaulted, each weighing at most its measure in `ms`.
pub open spec fn dflt_ok(ats: Seq<RawAttribute>, mm: int, ms: Seq<(nat, nat, nat)>) -> bool {
    forall|i: int|
        0 <= i < ms.len() ==> !ats[mm + i].specified && ats[mm + i].name.len() + ats[mm + i].value.len() + 1 <= (#[trigger] ms[i]).2
}

/// The defaulted attributes `ats[mm..mm + j]` weigh at most the first `j` measures.
proof fn lemma_dfw_upto(ats: Seq<RawAttribute>, mm: int, ms: Seq<(nat, nat, nat)>, j: int)
    requires
        0 <= mm <= ats.len(),
        ms.len() == ats.len() - mm,
        0 <= j <= ms.len(),
        forall|i: int| 0 <= i < mm ==> (#[trigger] ats[i]).specified,
        dflt_ok(ats, mm, ms),
    ensures
        dfw(ats, mm + j) <= combine_measures(ms.subrange(0, j)).2,
    decreases j,
{
    if j == 0 {
        lemma_dfw_specified(ats, mm);
        assert(ms.subrange(0, 0) =~= Seq::<(nat, nat, nat)>::empty());
    } else {
        lemma_dfw_upto(ats, mm, ms, j - 1);
        assert(ms.subrange(0, j) =~= ms.subrange(0, j - 1) + seq![ms[j - 1]]);
        crate::interp::t4a::lemma_combine_size(ms.subrange(0, j - 1), seq![ms[j - 1]]);
        reveal_with_fuel(combine_measures, 2);
        assert(seq![ms[j - 1]].subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
        assert(combine_measures(seq![ms[j - 1]]).2 == ms[j - 1].2);
        assert(ms[j - 1] == ms[j - 1]);
        assert(!ats[mm + (j - 1)].specified);
    }
}

proof fn lemma_dfw_specified(ats: Seq<RawAttribute>, k: int)
    requires
        0 <= k <= ats.len(),
        forall|i: int| 0 <= i < k ==> (#[trigger] ats[i]).specified,
    ensures
        dfw(ats, k) == 0,
    decreases k,
{
    if k > 0 {
        lemma_dfw_specified(ats, k - 1);
    }
}

/// The attributes of a tag: the specified ones first, as its names say, then the defaulted ones.
#[verifier::spinoff_prover]
proof fn lemma_ats_layout(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
    ensures
        spec_names(ats) == Seq::new(((ps.len() - 1) / 2) as nat, |i: int| ps[1 + 2 * i]),
        forall|i: int| 0 <= i < (ps.len() - 1) / 2 ==> (#[trigger] ats[i]).specified,
        forall|i: int| 0 <= i < ks.len() ==> !(#[trigger] ats[(ps.len() - 1) / 2 + i]).specified,
{
    hide(default_at);
    let mm = ((ps.len() - 1) / 2) as int;
    let specified = Seq::new(mm as nat, |i: int| ps[1 + 2 * i]);
    let a1 = ats.subrange(0, mm);
    let a2 = ats.subrange(mm, ats.len() as int);
    assert(ats =~= a1 + a2);
    crate::interp::treetags::lemma_spec_names_app(a1, a2);
    assert forall|i: int| 0 <= i < a1.len() implies (#[trigger] a1[i]).specified == true by {
        assert(specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
    }
    assert forall|i: int| 0 <= i < a2.len() implies (#[trigger] a2[i]).specified == false by {
        assert(a2[i] == ats[mm + i]);
        assert(defaulted_att(ctx, n, ats[mm + i].name, ks[i], ats[mm + i]));
    }
    crate::interp::treetags::lemma_spec_names_all(a1, true);
    crate::interp::treetags::lemma_spec_names_all(a2, false);
    assert(spec_names(ats) =~= specified) by {
        assert forall|i: int| 0 <= i < mm implies spec_names(ats)[i] == specified[i] by {
            assert(specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
            assert(a1[i] == ats[i]);
        }
    }
    assert forall|i: int| 0 <= i < mm implies (#[trigger] ats[i]).specified by {
        assert(a1[i] == ats[i]);
    }
    assert forall|i: int| 0 <= i < ks.len() implies !(#[trigger] ats[mm + i]).specified by {
        assert(a2[i] == ats[mm + i]);
    }
}

/// A defaulted attribute has a default.
proof fn lemma_defaulted_has(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, at: RawAttribute)
    requires
        defaulted_att(ctx, n, a, k, at),
    ensures
        has_default(ctx.sa, ctx.x0, n, a),
{
    let v = choose|v: Seq<u32>, t: Seq<u32>|
        #![trigger att_default_of(ctx.sa, ctx.x0, n, a, k, v), att_type_of(ctx.sa, ctx.x0, n, a, t)]
        att_default_of(ctx.sa, ctx.x0, n, a, k, v) && att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(
            dtd_roots(ctx.sa, ctx.x0)[k].0,
            t,
            v,
            at.value,
        );
    assert(att_default_of(ctx.sa, ctx.x0, n, a, k, v.0));
}

/// The `i`-th defaulted attribute of a tag.
proof fn lemma_ta_at(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>, i: int)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
        0 <= i < ks.len(),
    ensures
        0 <= (ps.len() - 1) / 2 + i < ats.len(),
        defaulted_att(ctx, n, ats[(ps.len() - 1) / 2 + i].name, ks[i], ats[(ps.len() - 1) / 2 + i]),
        default_at(ctx, n, ats[(ps.len() - 1) / 2 + i].name, ks[i], pos[i]),
        !Seq::new(((ps.len() - 1) / 2) as nat, |q: int| ps[1 + 2 * q]).contains(ats[(ps.len() - 1) / 2 + i].name),
{
    let mm = ((ps.len() - 1) / 2) as int;
    assert(defaulted_att(ctx, n, ats[mm + i].name, ks[i], ats[mm + i]));
}

/// A default the tag does not specify is among its defaulted attributes.
proof fn lemma_ta_has(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>, a: Seq<u32>) -> (i: int)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
        has_default(ctx.sa, ctx.x0, n, a),
        !Seq::new(((ps.len() - 1) / 2) as nat, |q: int| ps[1 + 2 * q]).contains(a),
    ensures
        0 <= i < ks.len(),
        ats[(ps.len() - 1) / 2 + i].name == a,
{
    let mm = ((ps.len() - 1) / 2) as int;
    choose|i: int| 0 <= i < ks.len() && #[trigger] ats[mm + i].name == a
}

/// The order of a tag's defaults.
proof fn lemma_ta_order(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>, i: int, j: int)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
        0 <= i < j < ks.len(),
    ensures
        ks[i] < ks[j] || (ks[i] == ks[j] && pos[i] < pos[j]),
{
}

/// The defaulted attributes' names list, once each, the defaults the tag does not specify.
#[verifier::spinoff_prover]
proof fn lemma_dflt_names(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
    ensures
        ({
            let mm = ((ps.len() - 1) / 2) as int;
            let specified = Seq::new(mm as nat, |i: int| ps[1 + 2 * i]);
            let l = Seq::new(ks.len(), |i: int| ats[mm + i].name);
            &&& l.no_duplicates()
            &&& forall|a: Seq<u32>| #[trigger] l.contains(a) <==> (has_default(ctx.sa, ctx.x0, n, a) && !specified.contains(a))
        }),
{
    hide(crate::interp::attrs::ta_body);
    hide(defaulted_att);
    hide(default_at);
    hide(has_default);
    let sa = ctx.sa;
    let x0 = ctx.x0;
    let mm = ((ps.len() - 1) / 2) as int;
    let specified = Seq::new(mm as nat, |i: int| ps[1 + 2 * i]);
    let l = Seq::new(ks.len(), |i: int| ats[mm + i].name);
    assert(l.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < l.len() && i != j implies l[i] != l[j] by {
            if l[i] == l[j] {
                lemma_ta_at(ctx, tag, n, ats, ps, ks, pos, i);
                lemma_ta_at(ctx, tag, n, ats, ps, ks, pos, j);
                crate::interp::attrs::lemma_default_at_unique(ctx, n, l[i], ks[i], pos[i], ks[j], pos[j]);
                if i < j {
                    lemma_ta_order(ctx, tag, n, ats, ps, ks, pos, i, j);
                } else {
                    lemma_ta_order(ctx, tag, n, ats, ps, ks, pos, j, i);
                }
            }
        }
    }
    assert forall|a: Seq<u32>| #[trigger] l.contains(a) <==> (has_default(sa, x0, n, a) && !specified.contains(a)) by {
        if l.contains(a) {
            let i = choose|i: int| 0 <= i < l.len() && l[i] == a;
            lemma_ta_at(ctx, tag, n, ats, ps, ks, pos, i);
            lemma_defaulted_has(ctx, n, ats[mm + i].name, ks[i], ats[mm + i]);
        }
        if has_default(sa, x0, n, a) && !specified.contains(a) {
            let i = lemma_ta_has(ctx, tag, n, ats, ps, ks, pos, a);
            assert(l[i] == a);
        }
    }
}

/// A default's measure that charges at least its attribute's weight.
pub open spec fn dm_ok(ctx: TreeCtx, n: Seq<u32>, at: RawAttribute, m: (nat, nat, nat)) -> bool {
    att_default_measure(ctx.sa, ctx.x0, n, at.name, m) && at.name.len() + at.value.len() + 1 <= m.2
}

/// A measure `dm_ok` holds of, if any.
pub open spec fn dm_of(ctx: TreeCtx, n: Seq<u32>, at: RawAttribute) -> (nat, nat, nat) {
    choose|m: (nat, nat, nat)| dm_ok(ctx, n, at, m)
}

proof fn lemma_dm_of(ctx: TreeCtx, n: Seq<u32>, at: RawAttribute, k: int)
    requires
        defaulted_att(ctx, n, at.name, k, at),
    ensures
        dm_ok(ctx, n, at, dm_of(ctx, n, at)),
{
    let m = lemma_dflt_one(ctx, n, at, k);
    assert(dm_ok(ctx, n, at, m));
}

/// One measure per defaulted attribute, each at least its weight.
#[verifier::spinoff_prover]
proof fn lemma_dflt_measures(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>) -> (ms: Seq<(nat, nat, nat)>)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
    ensures
        ms.len() == ks.len(),
        forall|i: int| 0 <= i < ks.len() ==> dm_ok(ctx, n, ats[(ps.len() - 1) / 2 + i], #[trigger] ms[i]),
{
    hide(crate::interp::attrs::ta_body);
    hide(defaulted_att);
    hide(default_at);
    hide(dm_ok);
    let mm = ((ps.len() - 1) / 2) as int;
    let ms = Seq::new(ks.len(), |i: int| dm_of(ctx, n, ats[mm + i]));
    assert forall|i: int| 0 <= i < ks.len() implies dm_ok(ctx, n, ats[mm + i], #[trigger] ms[i]) by {
        lemma_ta_at(ctx, tag, n, ats, ps, ks, pos, i);
        lemma_dm_of(ctx, n, ats[mm + i], ks[i]);
    }
    ms
}

/// **The defaults of a start event weigh at most the default measure of its names.**
#[verifier::spinoff_prover]
pub proof fn lemma_names_dm_w(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>) -> (m: (nat, nat, nat))
    requires
        tag_attributes(ctx, tag, n, ats),
    ensures
        names_dm(ctx.sa, ctx.x0, seq![n] + spec_names(ats), m),
        dfw(ats, ats.len() as int) <= m.2,
{
    hide(tag_attributes);
    hide(crate::interp::attrs::ta_body);
    hide(att_default_measure);
    hide(has_default);
    let sa = ctx.sa;
    let x0 = ctx.x0;
    let (ps, ks, pos) = crate::interp::attrs::lemma_ta_witness(ctx, tag, n, ats);
    let mm = ((ps.len() - 1) / 2) as int;
    let specified = Seq::new(mm as nat, |i: int| ps[1 + 2 * i]);
    let l = Seq::new(ks.len(), |i: int| ats[mm + i].name);
    lemma_ats_layout(ctx, tag, n, ats, ps, ks, pos);
    lemma_dflt_names(ctx, tag, n, ats, ps, ks, pos);
    let ms = lemma_dflt_measures(ctx, tag, n, ats, ps, ks, pos);
    let names = seq![n] + spec_names(ats);
    assert(names.subrange(1, names.len() as int) =~= specified);
    assert(names[0] == n);
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] att_default_measure(sa, x0, n, l[i], ms[i]) by {
        assert(dm_ok(ctx, n, ats[mm + i], ms[i]));
    }
    let m = combine_measures(ms);
    assert(ndm_body(sa, x0, names, m, l, ms));
    assert(names_dm(sa, x0, names, m));
    // The weight.
    assert(ms.len() == ats.len() - mm) by {
        reveal(crate::interp::attrs::ta_body);
    }
    assert(dflt_ok(ats, mm, ms)) by {
        assert forall|i: int| 0 <= i < ms.len() implies !ats[mm + i].specified && ats[mm + i].name.len() + ats[mm + i].value.len() + 1 <= (
        #[trigger] ms[i]).2 by {
            assert(!ats[(ps.len() - 1) / 2 + i].specified);
            assert(dm_ok(ctx, n, ats[mm + i], ms[i]));
        }
    }
    assert(0 <= mm <= ats.len()) by {
        reveal(crate::interp::attrs::ta_body);
    }
    lemma_dfw_upto(ats, mm, ms, ms.len() as int);
    assert(ms.subrange(0, ms.len() as int) =~= ms);
    m
}

/// **The defaults of start events weigh at most their names' default measure**, when every start
/// event has the attributes of some tag.
pub proof fn lemma_ev_dm(ctx: TreeCtx, evs: Seq<Event>) -> (m: (nat, nat, nat))
    requires
        ev_all(ta_ev(ctx), evs),
    ensures
        names_measure(ctx.sa, ctx.x0, ev_names(evs), m),
        esum(wdf(), evs) <= m.2,
    decreases evs.len(),
{
    let sa = ctx.sa;
    let x0 = ctx.x0;
    if evs.len() == 0 {
        let ms = Seq::<(nat, nat, nat)>::empty();
        assert(ev_names(evs) =~= Seq::<Seq<Seq<u32>>>::empty());
        assert(names_measure(sa, x0, ev_names(evs), combine_measures(ms)));
        combine_measures(ms)
    } else {
        let rest = evs.subrange(1, evs.len() as int);
        assert forall|i: int| 0 <= i < rest.len() implies ta_ev(ctx)(#[trigger] rest[i]) by {
            assert(rest[i] == evs[i + 1]);
        }
        let mr = lemma_ev_dm(ctx, rest);
        let msr = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ev_names(rest).len() && (forall|i: int| 0 <= i < ev_names(rest).len() ==> names_dm(sa, x0, ev_names(rest)[i], #[trigger] ms[i]))
                && mr == combine_measures(ms);
        assert(ta_ev(ctx)(evs[0]));
        match evs[0] {
            Event::Start(n, ats) => {
                let tag = choose|tag: Seq<u32>| #[trigger] tag_attributes(ctx, tag, n, ats);
                let m0 = lemma_names_dm_w(ctx, tag, n, ats);
                let nss = ev_names(evs);
                assert(nss == seq![seq![n] + spec_names(ats)] + ev_names(rest));
                let ms = seq![m0] + msr;
                assert(ms.subrange(1, ms.len() as int) =~= msr);
                assert forall|i: int| 0 <= i < nss.len() implies names_dm(sa, x0, nss[i], #[trigger] ms[i]) by {
                    if i > 0 {
                        assert(nss[i] == ev_names(rest)[i - 1]);
                        assert(ms[i] == msr[i - 1]);
                    }
                }
                let m = combine_measures(ms);
                assert(names_measure(sa, x0, nss, m));
                m
            },
            _ => {
                assert(ev_names(evs) == Seq::<Seq<Seq<u32>>>::empty() + ev_names(rest));
                assert(Seq::<Seq<Seq<u32>>>::empty() + ev_names(rest) =~= ev_names(rest));
                mr
            },
        }
    }
}

/// The document's measures, with those of its element's references `ns`.
#[verifier::spinoff_prover]
proof fn lemma_doc_md(t: Seq<u32>, b: Budget, x0: Seq<u32>, i: int, j: int, ns: Seq<RefT>, g: nat, ms: Seq<(nat, nat, nat)>) -> (md: (nat, nat, nat))
    requires
        crate::interp::t4a::p_doc_ok(t),
        crate::interp::entities::all_ok(t, b),
        crate::expansion::doc_split_raw(t, x0, i, j),
        crate::element::p_element()(t.subrange(i, j)),
        crate::expansion::element_refs()(t.subrange(i, j), ns),
        ms.len() == ns.len(),
        forall|k: int| 0 <= k < ns.len() ==> measure_at(dtd_text(t, x0), g)(ns[k].0, ns[k].1, #[trigger] ms[k]),
    ensures
        doc_measures(t, md),
        combine_measures(ms).2 <= md.2,
{
    let sa = doc_standalone(t);
    let me = combine_measures(ms);
    assert(measures_of(measure_at(dtd_text(t, x0), g), ns, me));
    reveal(crate::interp::entities::all_ok);
    let md0 = match dtd_read_b(sa, crate::expansion::budget_lim(b), x0) {
        ReadB::Ok(_, _, u) => u,
        _ => (0nat, 0nat, 0nat),
    };
    assert(dtd_measure(t, x0, md0));
    let mdf = crate::interp::t4a::lemma_dflt_measures_exist(t, x0, i, j);
    let md = combine_doc(combine_doc(md0, mdf), me);
    assert(doc_measures(t, md));
    md
}

/// The tree of a document, read at its one split.
#[verifier::spinoff_prover]
proof fn lemma_tree_witness(s: Seq<u32>, e: RawElement) -> (r: (Seq<u32>, int, int, nat))
    requires
        doc_tree(s, e),
    ensures
        crate::expansion::doc_split_raw(le_norm(s), r.0, r.1, r.2),
        crate::element::p_element()(le_norm(s).subrange(r.1, r.2)),
        tree_element_t(tree_ctx(le_norm(s), r.0), ref_nodes(nodes_at(tree_ctx(le_norm(s), r.0), r.3)))(
            le_norm(s).subrange(r.1, r.2),
            seq![RawNode::Element(e)],
        ),
{
    hide(tree_element_t);
    hide(nodes_at);
    hide(crate::expansion::doc_split_raw);
    hide(crate::element::p_element);
    hide(le_norm);
    let t = le_norm(s);
    let (x0, i, j, f) = choose|x0: Seq<u32>, i: int, j: int, f: nat|
        #![trigger crate::expansion::doc_split_raw(t, x0, i, j), nodes_at(tree_ctx(t, x0), f)]
        crate::expansion::doc_split_raw(t, x0, i, j) && tree_element_t(tree_ctx(t, x0), ref_nodes(nodes_at(tree_ctx(t, x0), f)))(
            t.subrange(i, j),
            seq![RawNode::Element(e)],
        );
    let ctx = tree_ctx(t, x0);
    let ec = ref_nodes(nodes_at(ctx, f));
    reveal(tree_element_t);
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ec, d)(t.subrange(i, j), seq![RawNode::Element(e)]);
    assert(crate::interp::content::tl(ec, crate::references::p_entity_ref()));
    crate::interp::treetags::lemma_tl_tree_at(ctx, ec, d);
    (x0, i, j, f)
}

/// Measures of the tree within the size limit bound both parts.
proof fn lemma_tree_size(s: Seq<u32>, e: RawElement, b: Budget, x0: Seq<u32>, i: int, j: int, md: (nat, nat, nat), mt: (nat, nat, nat))
    requires
        doc_tree(s, e),
        !tree_exceeds(le_norm(s), b, Limit::EntityExpansionSize),
        crate::expansion::doc_split_raw(le_norm(s), x0, i, j),
        crate::element::p_element()(le_norm(s).subrange(i, j)),
        doc_measures(le_norm(s), md),
        names_measure(doc_standalone(le_norm(s)), x0, nn(seq![RawNode::Element(e)]), mt),
    ensures
        md.2 + mt.2 <= b.max_size,
{
    let m = combine_doc(md, mt);
    crate::interp::treetags::lemma_tree_measures_names(s, e, x0, i, j, m);
    assert(tree_measures(le_norm(s), m));
    assert(!over(Limit::EntityExpansionSize, m, b));
}

/// **The weight of the raw tree** (decision 0022, fact 3): a document within budget whose tree is
/// within the size limit has a tree whose events weigh, with their attributes' names and values, at
/// most three times its text (with its line ends normalized) and its budget's size.
#[verifier::spinoff_prover]
pub proof fn lemma_tree_weight(s: Seq<u32>, e: RawElement, b: Budget)
    requires
        doc_tree(s, e),
        spec_expansion_result(le_norm(s), b) == ExpansionResult::WithinBudget,
        !tree_exceeds(le_norm(s), b, Limit::EntityExpansionSize),
    ensures
        esum(waf(), ser_node(RawNode::Element(e))) + esum(wdf(), ser_node(RawNode::Element(e))) <= 3 * le_norm(s).len() + 3
            * b.max_size,
{
    hide(spec_expansion_result);
    hide(tree_measures);
    hide(doc_measures);
    hide(names_measure);
    hide(tree_element_t);
    hide(doc_tree);
    hide(tree_exceeds);
    let t = le_norm(s);
    let sa = doc_standalone(t);
    crate::interp::t4a::lemma_within_not_exceeds(t, b);
    let (x0, i, j, f) = lemma_tree_witness(s, e);
    let ctx = tree_ctx(t, x0);
    let w = t.subrange(i, j);
    let o = seq![RawNode::Element(e)];
    // The tree without its defaults, against the element's references.
    let (ns, g, ms) = lemma_tree_w(ctx, f, w, o);
    lemma_tw_one(RawNode::Element(e));
    let md = lemma_doc_md(t, b, x0, i, j, ns, g, ms);
    // The defaults, against the defaults' measure of the elements' names.
    crate::interp::treenames::lemma_tree_ta(ctx, f, w, o);
    crate::interp::treetags::lemma_ser_one(RawNode::Element(e));
    let evs = ser_node(RawNode::Element(e));
    assert(ser_seq(o) == evs);
    let mt = lemma_ev_dm(ctx, evs);
    assert(nn(o) == ev_names(evs));
    lemma_tree_size(s, e, b, x0, i, j, md, mt);
}

} // verus!
