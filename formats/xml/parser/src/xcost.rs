//! The cost of the outcome of expansion against T4b's `work_bound` (decisions 0017, 0019, 0020 and
//! 0021): the sizes the stages after the budgeted reading depend on, bounded by the input, the
//! budget and the reference graph's work.

#[cfg(verus_only)]
use crate::dfltdecl::{att_has_refs, atts_with_refs};
#[cfg(verus_only)]
use crate::gebinds::{
    ge_bound, ge_decl_at, ge_declares, ge_first, lemma_at_any, lemma_gdd, lemma_ge_bridge,
};
#[cfg(verus_only)]
use crate::gerts::{rt_def, rt_ok};
#[cfg(verus_only)]
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::lemma_name_unique;
#[cfg(verus_only)]
use crate::norec::rt_switch_count;
#[cfg(verus_only)]
use crate::rgraph::tab_ok;
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use crate::theorems::{lg, root_has_refs, roots_with_refs};
#[cfg(verus_only)]
use crate::theorems::{rt_switches, switch_binding_at, switch_bindings};
#[cfg(verus_only)]
use crate::toproots::tops;
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::ge_decl_def;
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_entity_def;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{replacement_text, rt_of};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::str;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{anything, atoms_ok, det2, lemma_markupdecl_det, starts};
#[cfg(verus_only)]
use pruvo_xml_spec::params::DefaultRoot;
#[cfg(verus_only)]
use pruvo_xml_spec::params::any_text;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{
    Read, dtd_read, dtd_read_at, dtd_roots, read_item, read_text, roots_item, roots_text,
};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{
    ReadB, dtd_read_b, first_item, measure_inc, read_item_b, read_text_b,
};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::set_lib::{lemma_int_range, lemma_len_subset, lemma_map_size, set_int_range};

verus! {

// --- The length of the DTD as read ------------------------------------------------------------------

/// Reading an item writes at most the item itself, or, for an inclusion, the replacement text as
/// read between two spaces: what the item's length and the measure's growth pay for, two for each
/// inclusion and the size of its text.
#[verifier::spinoff_prover]
pub proof fn lemma_item_out(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
)
    ensures
        read_item_b(f, sa, lim, pre, own, cut, stack, u, it) matches ReadB::Ok(o, _, u2) ==> o.len() + 2 * u.1 + u.2 <= it.len()
            + 2 * u2.1 + u2.2,
    decreases f, it.len(), 0nat,
{
    hide(p_pe_reference);
    hide(wfc_pes_in_internal_subset);
    hide(pruvo_xml_spec::params::pe_rt);
    hide(pruvo_xml_spec::params::pe_rt_of);
    hide(pruvo_xml_spec::params::entity_or_attlist_decl);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pruvo_xml_spec::params::pe_rt_of(pre, n, r) {
            let r = pruvo_xml_spec::params::pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let u1 = measure_inc(u, stack.len() + 1, r);
                lemma_text_out((f - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(n), u1, r);
                reveal_strlit(" ");
            }
        }
    }
}

/// Reading a text writes at most the text, plus two for each inclusion and the size of its text.
#[verifier::spinoff_prover]
pub proof fn lemma_text_out(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
)
    ensures
        read_text_b(f, sa, lim, pre, own, cut, stack, u, t) matches ReadB::Ok(o, _, u2) ==> o.len() + 2 * u.1 + u.2 <= t.len() + 2
            * u2.1 + u2.2,
    decreases f, t.len(), 1nat,
{
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                own + it
            } else {
                own
            };
            lemma_item_out(f, sa, lim, pre, own, cut, stack, u, it);
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => {
                    lemma_text_out(f, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// **The DTD as read is at most the internal subset, plus two for each inclusion and the size of
/// its text**: `|o| ≤ |x| + 2 · count + size`, with the reading's measure, and so within
/// `|x| + 2 · max_count + max_size` for a reading within the budget.
pub proof fn lemma_dtd_out(sa: bool, lim: (nat, nat, nat), x: Seq<u32>)
    ensures
        dtd_read_b(sa, lim, x) matches ReadB::Ok(o, _, u) ==> o.len() <= x.len() + 2 * u.1 + u.2,
{
    lemma_text_out(lim.0 + 1, sa, lim, Seq::empty(), Seq::empty(), false, Seq::empty(), (0nat, 0nat, 0nat), x);
}


// --- The default-value roots: at most one per character of the DTD as read ------------------------

/// An item's default-value roots are at most what reading it writes.
#[verifier::spinoff_prover]
pub proof fn lemma_roots_item_le(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>)
    ensures
        read_item(f, sa, pre, own, cut, stack, it) matches Read::Ok(o, _) ==> roots_item(f, sa, pre, own, cut, stack, it).len()
            <= o.len(),
    decreases f, it.len(), 0nat,
{
    hide(pruvo_xml_spec::params::pe_text_rule);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pruvo_xml_spec::params::pe_rt_of(pre, n, r) {
            let r = pruvo_xml_spec::params::pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                lemma_roots_text_le((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), r);
                reveal_strlit(" ");
            }
        }
    } else if cut && pruvo_xml_spec::params::entity_or_attlist_decl()(it) {
    } else if p_attlist_decl()(it) {
        assert(p_markupdecl()(it));
        crate::atroots::lemma_is_attlist(it);
    }
}

/// A text's default-value roots are at most what reading it writes.
#[verifier::spinoff_prover]
pub proof fn lemma_roots_text_le(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>)
    ensures
        read_text(f, sa, pre, own, cut, stack, t) matches Read::Ok(o, _) ==> roots_text(f, sa, pre, own, cut, stack, t).len()
            <= o.len(),
    decreases f, t.len(), 1nat,
{
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                own + it
            } else {
                own
            };
            lemma_roots_item_le(f, sa, pre, own, cut, stack, it);
            match read_item(f, sa, pre, own, cut, stack, it) {
                Read::Ok(o1, c1) => {
                    lemma_roots_text_le(f, sa, pre + o1, own2, c1, stack, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// **The default-value roots are at most the DTD as read**: `|rs| ≤ |o|`.
pub proof fn lemma_roots_le(sa: bool, x: Seq<u32>)
    ensures
        dtd_read(sa, x) matches Read::Ok(o, _) ==> dtd_roots(sa, x).len() <= o.len(),
{
    if dtd_read(sa, x) is Ok {
        let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
        lemma_roots_text_le(f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x);
    }
}

/// D counts some of the roots.
pub proof fn lemma_rwr_le(rs: Seq<DefaultRoot>, m: int)
    requires
        m <= rs.len(),
    ensures
        roots_with_refs(rs, m) <= if m < 0 { 0 } else { m },
    decreases m,
{
    if m > 0 {
        lemma_rwr_le(rs, m - 1);
    }
}

/// K counts some of the positions.
pub proof fn lemma_sb_le(o: Seq<u32>, m: int)
    ensures
        switch_bindings(o, m) <= if m < 0 { 0 } else { m },
    decreases m,
{
    if m > 0 {
        lemma_sb_le(o, m - 1);
    }
}

// --- The switches: K of decision 0020 -------------------------------------------------------------

/// Two declarations at one position of `x` name the same entity.
pub proof fn lemma_at_name(x: Seq<u32>, n1: Seq<u32>, n2: Seq<u32>, i: int)
    requires
        ge_decl_at(x, n1, i, p_entity_def()),
        ge_decl_at(x, n2, i, p_entity_def()),
    ensures
        n1 == n2,
{
    let len = x.len() as int;
    let e1 = lemma_mid(ge_decl_def(n1, p_entity_def()), any_text(), x, i, len);
    let e2 = lemma_mid(ge_decl_def(n2, p_entity_def()), any_text(), x, i, len);
    lemma_gdd(n1, p_entity_def(), x.subrange(i, e1));
    lemma_gdd(n2, p_entity_def(), x.subrange(i, e2));
    lemma_markupdecl_det(anything());
    reveal(det2);
    assert(anything()(x.subrange(e1, e1)));
    assert(anything()(x.subrange(e2, e2)));
    assert(starts(anything(), x, e1));
    assert(starts(anything(), x, e2));
    assert(e1 == e2);
    lemma_name_unique(x.subrange(i, e1), n1, n2);
}

/// The entries among the first `m` whose replacement text holds a switch, as a set.
pub open spec fn sw_set(rts: Seq<Option<Vec<u32>>>, m: int) -> Set<int> {
    set_int_range(0, m).filter(|i: int| rts[i] is Some && rt_switches(rts[i]->Some_0@))
}

/// `sw_set` counts `rt_switch_count`.
proof fn lemma_sw_set(rts: Seq<Option<Vec<u32>>>, m: int)
    requires
        0 <= m,
    ensures
        sw_set(rts, m).len() == rt_switch_count(rts, m),
    decreases m,
{
    broadcast use vstd::set::lemma_set_filter;
    lemma_int_range(0, m);
    if m > 0 {
        lemma_int_range(0, m - 1);
    }
    if m == 0 {
        assert(sw_set(rts, m) =~= Set::<int>::empty());
    } else {
        lemma_sw_set(rts, m - 1);
        if rts[m - 1] is Some && rt_switches(rts[m - 1]->Some_0@) {
            assert(sw_set(rts, m) =~= sw_set(rts, m - 1).insert(m - 1));
        } else {
            assert(sw_set(rts, m) =~= sw_set(rts, m - 1));
        }
    }
}

/// The positions among the first `m` of `o` where a switch binding starts, as a set.
pub open spec fn sb_set(o: Seq<u32>, m: int) -> Set<int> {
    set_int_range(0, m).filter(|p: int| switch_binding_at(o, p))
}

/// `sb_set` counts `switch_bindings`.
proof fn lemma_sb_set(o: Seq<u32>, m: int)
    requires
        0 <= m,
    ensures
        sb_set(o, m).len() == switch_bindings(o, m),
    decreases m,
{
    broadcast use vstd::set::lemma_set_filter;
    lemma_int_range(0, m);
    if m > 0 {
        lemma_int_range(0, m - 1);
    }
    if m == 0 {
        assert(sb_set(o, m) =~= Set::<int>::empty());
    } else {
        lemma_sb_set(o, m - 1);
        if switch_binding_at(o, m - 1) {
            assert(sb_set(o, m) =~= sb_set(o, m - 1).insert(m - 1));
        } else {
            assert(sb_set(o, m) =~= sb_set(o, m - 1));
        }
    }
}

/// An entry with a switch is a switch binding at its entity's first declaration.
proof fn lemma_entry_sb(rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, i: int)
    requires
        atoms_ok(o, bs),
        0 <= i < rts.len(),
        rts.len() == g.gnm@.len(),
        rt_ok(rts, g, o, i),
        rts[i] is Some,
        rt_switches(rts[i]->Some_0@),
    ensures
        switch_binding_at(o, ge_first(o, g.gnm@[i])),
        ge_decl_at(o, g.gnm@[i], ge_first(o, g.gnm@[i]), p_entity_def()),
        0 <= ge_first(o, g.gnm@[i]) < o.len(),
{
    let r = rts[i]->Some_0@;
    let n = g.gnm@[i];
    reveal(rt_ok);
    assert(ge_bound(o, n, rt_def(r)));
    lemma_at_any(o, n, ge_first(o, n), rt_def(r));
    lemma_ge_bridge(o, bs, n, rt_def(r));
    assert(rt_def(r) =~= (|t: Seq<u32>| replacement_text(t, r)));
    assert(rt_of(o, n, r));
    assert(ge_declares(o, n));
}

/// **The table's entries with a switch are at most K**: each is the binding declaration of its own
/// entity, which starts at its own position of the DTD as read `o` (`theorems::switch_bindings`).
#[verifier::spinoff_prover]
pub proof fn lemma_switches_le(rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>)
    requires
        atoms_ok(o, bs),
        tab_ok(g, o),
        rts.len() == g.gnm@.len(),
        forall|i: int| 0 <= i < rts.len() ==> #[trigger] rt_ok(rts, g, o, i),
    ensures
        rt_switch_count(rts, rts.len() as int) <= switch_bindings(o, o.len() as int),
{
    hide(rt_ok);
    hide(switch_binding_at);
    hide(ge_decl_at);
    hide(rt_switches);
    broadcast use vstd::set::lemma_set_filter;
    let m = rts.len() as int;
    let l = o.len() as int;
    lemma_int_range(0, m);
    lemma_int_range(0, l);
    let f = |i: int| ge_first(o, g.gnm@[i]);
    let s1 = sw_set(rts, m);
    let s2 = sb_set(o, l);
    lemma_sw_set(rts, m);
    lemma_sb_set(o, l);
    assert forall|i: int| #[trigger] s1.contains(i) implies s2.contains(f(i)) by {
        lemma_entry_sb(rts, g, o, bs, i);
    }
    assert(s1.injective_on(f)) by {
        assert forall|i: int, j: int| s1.contains(i) && s1.contains(j) && #[trigger] f(i) == #[trigger] f(j) implies i == j by {
            lemma_entry_sb(rts, g, o, bs, i);
            lemma_entry_sb(rts, g, o, bs, j);
            lemma_at_name(o, g.gnm@[i], g.gnm@[j], f(i));
        }
    }
    let img = s1.map(f);
    lemma_map_size(s1, img, f);
    assert(img.subset_of(s2)) by {
        assert forall|p: int| #[trigger] img.contains(p) implies s2.contains(p) by {
            let i = choose|i: int| s1.contains(i) && f(i) == p;
        }
    }
    lemma_len_subset(img, s2);
}


// --- The default values' roots: D of decision 0020 ---------------------------------------------------

/// Counting declarations with references over two lists end to end adds the counts.
proof fn lemma_awr_cat(a: Seq<(Seq<u32>, Seq<u32>)>, b: Seq<(Seq<u32>, Seq<u32>)>, k: int)
    requires
        0 <= k <= b.len(),
    ensures
        atts_with_refs(a + b, a.len() + k) == atts_with_refs(a, a.len() as int) + atts_with_refs(b, k),
    decreases k,
{
    if k == 0 {
        lemma_awr_prefix(a, a + b, a.len() as int);
    } else {
        lemma_awr_cat(a, b, k - 1);
        assert((a + b)[a.len() + k - 1] == b[k - 1]);
    }
}

/// The count over a prefix depends only on the prefix.
proof fn lemma_awr_prefix(a: Seq<(Seq<u32>, Seq<u32>)>, c: Seq<(Seq<u32>, Seq<u32>)>, k: int)
    requires
        0 <= k <= a.len(),
        k <= c.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] c[j] == a[j],
    ensures
        atts_with_refs(c, k) == atts_with_refs(a, k),
    decreases k,
{
    if k > 0 {
        lemma_awr_prefix(a, c, k - 1);
    }
}

/// Counting the roots with references, the first root first.
proof fn lemma_rwr_front(rs: Seq<DefaultRoot>, k: int)
    requires
        1 <= k <= rs.len(),
    ensures
        roots_with_refs(rs, k) == (if root_has_refs(rs[0]) {
            1nat
        } else {
            0nat
        }) + roots_with_refs(rs.subrange(1, rs.len() as int), k - 1),
    decreases k,
{
    if k > 1 {
        lemma_rwr_front(rs, k - 1);
        assert(rs.subrange(1, rs.len() as int)[k - 2] == rs[k - 1]);
    } else {
        assert(roots_with_refs(rs, 0) == 0);
        assert(roots_with_refs(rs.subrange(1, rs.len() as int), 0) == 0);
    }
}

/// **The internal subset's own roots with references are at most D**: they are among the roots of
/// the DTD as read (`toproots::tops`), and a declaration has a reference in its default values
/// whichever list it is counted in.
pub proof fn lemma_tops_refs_le(rs: Seq<DefaultRoot>)
    ensures
        atts_with_refs(tops(rs), tops(rs).len() as int) <= roots_with_refs(rs, rs.len() as int),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let rest = rs.subrange(1, rs.len() as int);
        lemma_tops_refs_le(rest);
        lemma_rwr_front(rs, rs.len() as int);
        let h: Seq<(Seq<u32>, Seq<u32>)> = if rs[0].2 {
            seq![(rs[0].1, rs[0].3)]
        } else {
            Seq::empty()
        };
        assert(tops(rs) == h + tops(rest));
        lemma_awr_cat(h, tops(rest), tops(rest).len() as int);
        if rs[0].2 {
            assert(atts_with_refs(h, 1) == atts_with_refs(h, 0) + if att_has_refs(h[0].1) {
                1nat
            } else {
                0nat
            });
            assert(att_has_refs(rs[0].3) == root_has_refs(rs[0]));
        }
    }
}


// --- Logarithms ------------------------------------------------------------------------------------

/// `2^e`.
pub open spec fn two_to(e: nat) -> nat
    decreases e,
{
    if e == 0 {
        1
    } else {
        2 * two_to((e - 1) as nat)
    }
}

/// A positive number is below the power of two above its `lg`.
proof fn lemma_below_two_to(m: nat)
    requires
        m >= 1,
    ensures
        m < two_to(lg(m) + 1),
    decreases m,
{
    if m > 1 {
        lemma_below_two_to(m / 2);
        let h = (m / 2) as nat;
        assert(lg(m) == 1 + lg(h));
        assert(two_to(lg(m) + 1) == 2 * two_to(lg(h) + 1));
    } else {
        assert(lg(m) == 0);
        assert(two_to(1) == 2 * two_to(0));
    }
}

/// A number at most `2^c` has a `clog` at most `c`.
proof fn lemma_clog_le(m: nat, c: nat)
    requires
        m <= two_to(c),
    ensures
        clog(m) <= c,
    decreases c,
{
    if m > 1 {
        assert(c > 0);
        assert(((m + 1) / 2) as nat <= two_to((c - 1) as nat));
        lemma_clog_le(((m + 1) / 2) as nat, (c - 1) as nat);
    }
}

/// `2^(a + b) = 2^a · 2^b`.
proof fn lemma_two_to_add(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
    decreases a,
{
    if a > 0 {
        let a1 = (a - 1) as nat;
        lemma_two_to_add(a1, b);
        assert(two_to(a) == 2 * two_to(a1));
        assert((a + b - 1) as nat == a1 + b);
        assert(two_to(a + b) == 2 * two_to(a1 + b));
        let x = two_to(a1);
        let y = two_to(b);
        let z = two_to(a);
        assert(z * y == 2 * (x * y)) by (nonlinear_arith)
            requires
                z == 2 * x,
        ;
        assert(two_to(a1 + b) == x * y);
        assert(two_to(a + b) == 2 * (x * y));
    } else {
        assert(a + b == b);
        assert(two_to(a) == 1);
        assert(1 * two_to(b) == two_to(b));
    }
}

/// `lg` grows with its argument.
pub proof fn lemma_lg_mono(m1: nat, m2: nat)
    requires
        m1 <= m2,
    ensures
        lg(m1) <= lg(m2),
    decreases m2,
{
    if m1 > 1 {
        lemma_lg_mono(m1 / 2, m2 / 2);
    }
}

/// **`clog` of up to the square of `m` is at most `2 · lg m + 2`**: the sizes of Bind's tree and
/// the tables over it are at most the square of the input (`dtree::lemma_sum_square`), so their
/// logarithms stay within twice T4b's.
pub proof fn lemma_clog_square(k: nat, m: nat)
    requires
        k <= m * m,
    ensures
        clog(k) <= 2 * lg(m) + 2,
{
    if m == 0 {
        assert(k == 0);
    } else {
        let l = lg(m);
        lemma_below_two_to(m);
        let p = two_to(l + 1);
        assert(m * m <= p * p) by (nonlinear_arith)
            requires
                m < p,
                m >= 1,
        ;
        lemma_two_to_add(l + 1, l + 1);
        assert(k <= two_to(2 * l + 2));
        lemma_clog_le(k, 2 * l + 2);
    }
}

// --- Sizes of the stages' inputs -------------------------------------------------------------------

/// Items that tile `[i, j)` end at least one past their index.
proof fn lemma_items_end(t: Seq<u32>, v: Seq<crate::skeleton::Item>, i: int, j: int, ks: spec_fn(crate::skeleton::Part) -> bool, q: int)
    requires
        crate::skeleton::items_tile(t, v, i, j, ks),
        0 <= q < v.len(),
    ensures
        v[q].end >= i + q + 1,
    decreases q,
{
    assert(crate::skeleton::item_ok(t, v[q]));
    if q > 0 {
        lemma_items_end(t, v, i, j, ks, q - 1);
        assert(v[q - 1].end == v[q].start);
    }
}

/// Items that tile `[i, j)` number at most `j - i`: each is at least one character.
pub proof fn lemma_items_len(t: Seq<u32>, v: Seq<crate::skeleton::Item>, i: int, j: int, ks: spec_fn(crate::skeleton::Part) -> bool)
    requires
        crate::skeleton::items_tile(t, v, i, j, ks),
    ensures
        v.len() <= j - i,
{
    if v.len() > 0 {
        lemma_items_end(t, v, i, j, ks, v.len() - 1);
    }
}

/// The `AttlistDecl`s from item `q` on are at most the items from `q` on.
pub proof fn lemma_att_from_len(t: Seq<u32>, v: Seq<crate::skeleton::Item>, q: int)
    requires
        0 <= q <= v.len(),
    ensures
        crate::toproots::att_from(t, v, q).len() <= v.len() - q,
    decreases v.len() - q,
{
    if q < v.len() {
        lemma_att_from_len(t, v, q + 1);
    }
}

/// The internal subset and the document element are parts of the document.
pub proof fn lemma_skel_sizes(t: Seq<u32>, s: crate::skeleton::Skeleton)
    requires
        crate::skeleton::skeleton_ok(t, s),
    ensures
        crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)).len() <= t.len(),
        s.body.el_start <= s.body.el_end <= t.len(),
{
    crate::entexempt::lemma_skel_parts(t, s);
}

// --- One root's bound --------------------------------------------------------------------------------

/// `sort_bound(3T, T) ≤ 104 · (T · (L + 1)) + 1` when `clog(T) ≤ L`.
pub proof fn lemma_sort3(tt: nat, l: nat)
    requires
        clog(tt) <= l,
    ensures
        crate::sortnames::sort_bound(3 * tt, tt) <= 104 * (tt * (l + 1)) + 1,
{
    let c = clog(tt);
    assert(20 * (3 * tt + tt) * (c + 1) + 24 * tt + 1 <= 104 * (tt * (l + 1)) + 1) by (nonlinear_arith)
        requires
            c <= l,
    ;
}

/// The work for one root (`dfltall::root_bound`, `dfltmeas::dmeas_bound`, `dfltdecl::decl_bound`)
/// is within `2700 · (T + d) · (L + 1) + 40`.
pub proof fn lemma_per_root(n: nat, tt: nat, m: nat, w: int, d: int, l: nat)
    requires
        n <= tt,
        m <= tt + 1,
        0 <= w <= tt,
        0 <= d,
        clog(tt) <= l,
    ensures
        crate::dfltall::root_bound(n, tt, m, w, d) <= 2700 * ((tt + d) * (l + 1)) + 40,
        crate::dfltmeas::dmeas_bound(n, tt, m, w, d) <= 2700 * ((tt + d) * (l + 1)) + 40,
        crate::dfltdecl::decl_bound(n as int, tt, m as int, w, tt as int) <= 2700 * ((tt + d) * (l + 1)) + 40,
{
    lemma_sort3(tt, l);
    let c = clog(tt);
    let l1 = l + 1;
    assert((10 * c + 2004) * w <= 2014 * (tt * l1) && (c + 1) * (5 * d + 12 * tt) <= 5 * (d * l1) + 12 * (tt * l1) && (20 * c
        + 1128) * w <= 1148 * (tt * l1) && 2 * (c + 1) * (5 * d) <= 10 * (d * l1) && (20 * c + 1807) * w <= 1827 * (tt * l1) && (c
        + 1) * (10 * tt) <= 10 * (tt * l1) && tt <= tt * l1 && d <= d * l1 && (tt + d) * l1 == tt * l1 + d * l1)
        by (nonlinear_arith)
        requires
            0 <= c <= l,
            l1 == l + 1,
            0 <= w <= tt,
            0 <= d,
    ;
    assert(tt * (l + 1) == tt * l1);
}

// --- The stages' costs in a few measures ----------------------------------------------------------------

/// The sizes the costs of the stages after a successful budgeted reading depend on, bounded by the
/// document `t`, the DTD as read `o`, Bind's tree's size `T` (`tree_sum`), the log `l ≥ clog(T)`,
/// and D and K of decision 0020.
pub open spec fn xfacts(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
    rg: &crate::declchecks::RawGraph,
    l: nat,
) -> bool {
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    let tv = d.tv@;
    let n = d.ge.gnm@.len();
    let items = d.tr.infos@[0].items@;
    let af = crate::toproots::att_from(tv[0], items, 0);
    let rs = dtd_roots(d.sa, x);
    let dd = roots_with_refs(rs, rs.len() as int);
    let kk = switch_bindings(o, o.len() as int);
    &&& x.len() <= t.len()
    &&& 0 <= s.body.el_end - s.body.el_start <= t.len()
    &&& tv.len() > 0
    &&& crate::dtree::lens(tv) == tt
    &&& tv.len() <= tt + 1
    &&& n <= tt
    &&& xg.rts@.len() == n
    &&& 0 <= crate::rgraph::rw(xg.rts@, xg.rts@.len() as int) <= tt
    &&& xg.gn.names.v@.len() <= tt
    &&& xg.unp.v@.len() <= tt && xg.ext.v@.len() <= tt
    &&& crate::sortnames::wrange(xg.unp.v@, 0, xg.unp.v@.len() as int) <= 3 * tt
    &&& crate::sortnames::wrange(xg.ext.v@, 0, xg.ext.v@.len() as int) <= 3 * tt
    &&& rg.rts@.len() == n
    &&& 0 <= crate::rgraph::rw(rg.rts@, rg.rts@.len() as int) <= tt
    &&& rg.gn.names.v@.len() <= tt
    &&& items.len() <= x.len()
    &&& af.len() <= items.len()
    &&& clog(tt) <= l
    &&& rs.len() <= o.len()
    &&& dd <= rs.len()
    &&& kk <= o.len()
    &&& rt_switch_count(xg.rts@, xg.rts@.len() as int) <= kk
    &&& (crate::entexempt::skel_sa(t, s) || crate::entexempt::skel_dg(t, s)) ==> atts_with_refs(af, af.len() as int) <= dd
    &&& o.len() <= x.len() + 2 * b.max_count + b.max_size
}

/// The checks of the references and of the default values' roots (`xresult::ref_cost`).
#[verifier::spinoff_prover]
pub proof fn lemma_ref_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
    rg: &crate::declchecks::RawGraph,
    l: nat,
)
    requires
        xfacts(t, s, b, o, d, xg, rg, l),
    ensures
        ({
            let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
            let tt = crate::theorems::tree_sum(x, true);
            let rs = dtd_roots(d.sa, x);
            let dd = roots_with_refs(rs, rs.len() as int);
            let kk = switch_bindings(o, o.len() as int);
            let y = (tt + o.len()) * (l + 1);
            crate::xresult::ref_cost(t, s, o, d, xg) <= 2000 * tt + 2000 * (tt * (l + 1)) + 10 * (t.len() * (l + 1)) + 15
                * t.len() + 3000 * (dd * y + kk * y) + 700 * o.len() + 100
        }),
{
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    let tv = d.tv@;
    let n = d.ge.gnm@.len();
    let rs = dtd_roots(d.sa, x);
    let dd = roots_with_refs(rs, rs.len() as int);
    let kk = switch_bindings(o, o.len() as int);
    let ol = o.len() as int;
    let l1 = l + 1;
    let y = (tt + ol) * l1;
    let el = s.body.el_end - s.body.el_start;
    let rts = xg.rts@;
    let w = crate::rgraph::rw(rts, rts.len() as int);
    let lgx = clog(xg.gn.names.v@.len() as nat);
    let wu = crate::sortnames::wrange(xg.unp.v@, 0, xg.unp.v@.len() as int);
    let wx = crate::sortnames::wrange(xg.ext.v@, 0, xg.ext.v@.len() as int);
    let rsc = rt_switch_count(rts, rts.len() as int);
    let rb = crate::dfltall::root_bound(n as nat, tt, tv.len(), w, ol);
    crate::sortnames::lemma_clog_mono(xg.gn.names.v@.len() as nat, tt);
    lemma_sort3(tt, l);
    lemma_per_root(n as nat, tt, tv.len(), w, ol, l);
    assert((10 * lgx + 1000) * w <= 1010 * (tt * l1) && (lgx + 1) * (5 * el + 2 * wu + 2 * wx) <= 5 * (t.len() * l1) + 12 * (tt
        * l1) && rsc * (20 * rts.len() + 10 * w + 5) <= 30 * (kk * y) + 5 * kk && dd * rb <= 2700 * (dd * y) + 40 * dd)
        by (nonlinear_arith)
        requires
            0 <= lgx <= l,
            l1 == l + 1,
            0 <= w <= tt,
            0 <= el <= t.len(),
            0 <= wu <= 3 * tt,
            0 <= wx <= 3 * tt,
            0 <= rsc <= kk,
            rts.len() <= tt,
            y == (tt + ol) * l1,
            ol >= 0,
            0 <= dd,
            rb <= 2700 * y + 40,
    ;
    assert(tt * (l + 1) == tt * l1 && t.len() * (l + 1) == t.len() * l1);
}

/// Entity Declared over the subset's own declarations (`xresult::decl_cost`).
#[verifier::spinoff_prover]
pub proof fn lemma_decl_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
    rg: &crate::declchecks::RawGraph,
    l: nat,
)
    requires
        xfacts(t, s, b, o, d, xg, rg, l),
    ensures
        ({
            let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
            let tt = crate::theorems::tree_sum(x, true);
            let rs = dtd_roots(d.sa, x);
            let dd = roots_with_refs(rs, rs.len() as int);
            let y = (tt + o.len()) * (l + 1);
            crate::xresult::decl_cost(t, s, d, rg) <= 200 * tt + 2000 * (tt * (l + 1)) + 10 * (t.len() * (l + 1)) + 50 * t.len()
                + 3000 * (dd * y) + 40 * o.len() + 200
        }),
{
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    let tv = d.tv@;
    let n = d.ge.gnm@.len();
    let rs = dtd_roots(d.sa, x);
    let dd = roots_with_refs(rs, rs.len() as int);
    let ol = o.len() as int;
    let l1 = l + 1;
    let y = (tt + ol) * l1;
    let el = s.body.el_end - s.body.el_start;
    let rlg = clog(rg.gn.names.v@.len() as nat);
    let rr = crate::rgraph::rw(rg.rts@, rg.rts@.len() as int);
    let af = crate::toproots::att_from(tv[0], d.tr.infos@[0].items@, 0);
    let awr = atts_with_refs(af, af.len() as int);
    let db = crate::dfltdecl::decl_bound(n as int, tt, tv.len() as int, rr, tt as int);
    crate::sortnames::lemma_clog_mono(rg.gn.names.v@.len() as nat, tt);
    lemma_sort3(tt, l);
    lemma_per_root(n as nat, tt, tv.len(), rr, ol, l);
    assert((10 * rlg + 1000) * rr <= 1010 * (tt * l1) && (rlg + 1) * (10 * el) <= 10 * (t.len() * l1) && (10 * rlg + 807) * rr
        <= 817 * (tt * l1)) by (nonlinear_arith)
        requires
            0 <= rlg <= l,
            l1 == l + 1,
            0 <= rr <= tt,
            0 <= el <= t.len(),
    ;
    if crate::entexempt::skel_sa(t, s) || crate::entexempt::skel_dg(t, s) {
        assert(awr * db <= 2700 * (dd * y) + 40 * dd) by (nonlinear_arith)
            requires
                0 <= awr <= dd,
                db <= 2700 * y + 40,
                y >= 0,
        ;
    }
    assert(tt * (l + 1) == tt * l1 && t.len() * (l + 1) == t.len() * l1);
}

/// The limits: the measures of the document element and of the default values
/// (`xoutcome::limits_cost`).
#[verifier::spinoff_prover]
pub proof fn lemma_limits_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
    rg: &crate::declchecks::RawGraph,
    l: nat,
)
    requires
        xfacts(t, s, b, o, d, xg, rg, l),
    ensures
        ({
            let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
            let tt = crate::theorems::tree_sum(x, true);
            let rs = dtd_roots(d.sa, x);
            let dd = roots_with_refs(rs, rs.len() as int);
            let y = (tt + o.len()) * (l + 1);
            crate::xoutcome::limits_cost(t, s, o, d, xg) <= 900 * tt + 200 * (tt * (l + 1)) + 10 * (t.len() * (l + 1)) + 10
                * t.len() + 3000 * (dd * y) + 500 * o.len() + 20
        }),
{
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    let tv = d.tv@;
    let n = d.ge.gnm@.len();
    let rs = dtd_roots(d.sa, x);
    let dd = roots_with_refs(rs, rs.len() as int);
    let ol = o.len() as int;
    let l1 = l + 1;
    let y = (tt + ol) * l1;
    let el = s.body.el_end - s.body.el_start;
    let rts = xg.rts@;
    let w = crate::rgraph::rw(rts, rts.len() as int);
    let lgx = clog(xg.gn.names.v@.len() as nat);
    let mb = crate::dfltmeas::dmeas_bound(n as nat, tt, tv.len(), w, ol);
    crate::sortnames::lemma_clog_mono(xg.gn.names.v@.len() as nat, tt);
    lemma_per_root(n as nat, tt, tv.len(), w, ol, l);
    assert(2 * (lgx + 1) * (5 * el) <= 10 * (t.len() * l1) && (108 + 10 * (lgx + 1)) * w <= 118 * (tt * l1) && dd * mb <= 2700
        * (dd * y) + 40 * dd) by (nonlinear_arith)
        requires
            0 <= lgx <= l,
            l1 == l + 1,
            0 <= w <= tt,
            0 <= el <= t.len(),
            0 <= dd,
            mb <= 2700 * y + 40,
    ;
    assert(tt * (l + 1) == tt * l1 && t.len() * (l + 1) == t.len() * l1);
}

/// The budgeted reading and Bind (`dtdb::dtdb_cost`).
#[verifier::spinoff_prover]
pub proof fn lemma_dtdb_le(t: Seq<u32>, s: crate::skeleton::Skeleton, b: pruvo_xml_spec::expansion::Budget, l: nat)
    requires
        crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)).len() <= t.len(),
        clog(crate::theorems::tree_sum(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)), true)) <= l,
    ensures
        ({
            let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
            let tt = crate::theorems::tree_sum(x, true);
            crate::dtdb::dtdb_cost(t, s, b) <= 8000 * crate::theorems::bind_work_of(pruvo_xml_spec::params::doc_standalone(t), x)
                + 600 * (tt * (l + 1)) + 1300 * tt + 1020 * t.len() + 1000 * b.max_size + 3000 * b.max_count + 12300
        }),
{
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    let bw = crate::theorems::bind_work_of(pruvo_xml_spec::params::doc_standalone(t), x);
    let sz = x.len() + b.max_size + 3 * b.max_count;
    crate::dtree::lemma_count_le(x);
    lemma_sort3(tt, l);
    assert(crate::readbm::RK == 1000 && crate::bindcache::BIND_K == 1000);
    assert((crate::readbm::RK as int) * sz == 1000 * sz);
    assert(4 * (crate::bindcache::BIND_K as nat) * bw == 4000 * bw);
    assert(5 * (crate::bindcache::BIND_K as nat) == 5000);
}

/// The sizes of `xfacts` hold after a successful budgeted reading, with the graphs the checks build.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_xfacts(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
    bs: Seq<int>,
    rg: &crate::declchecks::RawGraph,
    x1: Seq<u32>,
    bs1: Seq<int>,
)
    requires
        crate::skeleton::skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s))),
        crate::dtdb::rest_ok(t, s, b, o, d),
        crate::xresult::xgraph_ok(d, o, xg, bs),
        crate::declchecks::raw_graph_ok(&d.tr, rg, x1, bs1, d.ge.gnm@, d.tv@),
    ensures
        xfacts(t, s, b, o, d, xg, rg, clog(crate::theorems::tree_sum(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)), true))),
{
    hide(pruvo_xml_spec::dtd::p_int_subset);
    hide(dtd_read_b);
    hide(crate::gepos::gpos_ok);
    hide(crate::rgraph::path_ctx);
    hide(crate::rawtab::raw_ok);
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    let tv = d.tv@;
    let items = d.tr.infos@[0].items@;
    let af = crate::toproots::att_from(tv[0], items, 0);
    let rs = dtd_roots(d.sa, x);
    lemma_skel_sizes(t, s);
    crate::dtree::lemma_count_le(x);
    reveal(crate::getab::names_within);
    crate::dfltall::lemma_rw_nonneg(xg.rts@, xg.rts@.len() as int);
    crate::dfltall::lemma_rw_nonneg(rg.rts@, rg.rts@.len() as int);
    crate::xresult::lemma_rest_root(t, s, b, o, d);
    assert(crate::skeleton::items_tile(tv[0], items, 0, tv[0].len() as int, crate::skeleton::subset_kind()));
    lemma_items_len(tv[0], items, 0, tv[0].len() as int, crate::skeleton::subset_kind());
    lemma_att_from_len(tv[0], items, 0);
    lemma_roots_le(d.sa, x);
    lemma_rwr_le(rs, rs.len() as int);
    lemma_sb_le(o, o.len() as int);
    assert(crate::rgraph::path_ctx(&xg.gr, xg.rts@, &d.ge, o, bs));
    reveal(crate::rgraph::path_ctx);
    lemma_switches_le(xg.rts@, &d.ge, o, bs);
    lemma_dtd_out(d.sa, pruvo_xml_spec::expansion::budget_lim(b), x);
    reveal(dtd_read_b);
    pruvo_xml_spec::interp::params::lemma_dtd_read_b_within(d.sa, pruvo_xml_spec::expansion::budget_lim(b), x);
    if crate::entexempt::skel_sa(t, s) || crate::entexempt::skel_dg(t, s) {
        crate::xresult::lemma_declaring_uncut(t, s);
        crate::kindwalk::lemma_doc_sa(t, s);
        assert(x.subrange(0, x.len() as int) =~= x);
        assert(pruvo_xml_spec::entities::int_subset_without_pe() == pruvo_xml_spec::grammar::star(crate::entnames::isw_piece()));
        crate::entnames::lemma_isw_iff(x, items, 0, x.len() as int);
        crate::toproots::lemma_tops_dtd(d.sa, x, items);
        lemma_tops_refs_le(rs);
    }
}

// --- The bound -----------------------------------------------------------------------------------------

/// The constant of the expansion stage's bound.
pub const XR_C: u64 = 32768;

/// **The work bound of the expansion stage**, in the shape of T4b's `work_bound` (decisions 0017,
/// 0019, 0020 and 0021): `XR_C · (n + B + R) · (lg n + 1)` with `n = |t| + max_size + max_count + 1`,
/// `B` Bind's work and `R` the reference graph's on the document's internal subset.
pub open spec fn xr_bound(t: Seq<u32>, s: crate::skeleton::Skeleton, b: pruvo_xml_spec::expansion::Budget) -> nat {
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let n0 = t.len() + b.max_size as nat + b.max_count as nat + 1;
    XR_C as nat * (n0 + crate::theorems::bind_work_of(sa, x) + crate::theorems::ref_work_of(sa, x, b)) * (lg(n0) + 1)
}

/// The log of the replacement texts' size is within three times T4b's.
proof fn lemma_log3(t: Seq<u32>, s: crate::skeleton::Skeleton, b: pruvo_xml_spec::expansion::Budget)
    requires
        crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)).len() <= t.len(),
    ensures
        clog(crate::theorems::tree_sum(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)), true)) + 1 <= 3 * (lg(
            t.len() + b.max_size as nat + b.max_count as nat + 1,
        ) + 1),
{
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let n0 = t.len() + b.max_size as nat + b.max_count as nat + 1;
    crate::dtree::lemma_sum_square(x);
    lemma_clog_square(crate::theorems::tree_sum(x, true), x.len());
    lemma_lg_mono(x.len(), n0);
}

/// The budgeted reading and Bind alone are within the bound.
pub proof fn lemma_dtdb_bound(t: Seq<u32>, s: crate::skeleton::Skeleton, b: pruvo_xml_spec::expansion::Budget)
    requires
        crate::skeleton::skeleton_ok(t, s),
    ensures
        crate::dtdb::dtdb_cost(t, s, b) + 1 <= xr_bound(t, s, b),
{
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let tt = crate::theorems::tree_sum(x, true);
    let l = clog(tt);
    let n0 = t.len() + b.max_size as nat + b.max_count as nat + 1;
    let g = lg(n0) + 1;
    let bw = crate::theorems::bind_work_of(sa, x);
    let rw = crate::theorems::ref_work_of(sa, x, b);
    lemma_skel_sizes(t, s);
    lemma_dtdb_le(t, s, b, l);
    lemma_log3(t, s, b);
    assert(tt * (l + 1) <= 3 * (tt * g) && 2 * (tt * g) <= bw * g && n0 <= n0 * g && bw <= bw * g && 0 <= rw * g
        && XR_C as nat * (n0 + bw + rw) * g == 32768 * (n0 * g) + 32768 * (bw * g) + 32768 * (rw * g)) by (nonlinear_arith)
        requires
            l + 1 <= 3 * g,
            g >= 1,
            2 * tt <= bw,
            XR_C == 32768,
    ;
}

/// **The expansion stage is within its bound**: once the budgeted reading has succeeded with the
/// DTD as read `o` and the tables `d`, and the checks have built the graphs `xg` and `rg`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xr_bound(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
    bs: Seq<int>,
    rg: &crate::declchecks::RawGraph,
)
    requires
        crate::skeleton::skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s))),
        crate::dtdb::rest_ok(t, s, b, o, d),
        crate::xresult::xgraph_ok(d, o, xg, bs),
        exists|x1: Seq<u32>, bs1: Seq<int>| #[trigger] crate::declchecks::raw_graph_ok(&d.tr, rg, x1, bs1, d.ge.gnm@, d.tv@),
    ensures
        crate::xoutcome::xr_cost(t, s, b, o, d, xg, rg) <= xr_bound(t, s, b),
{
    hide(crate::xresult::ref_cost);
    hide(crate::xresult::decl_cost);
    hide(crate::xoutcome::limits_cost);
    hide(crate::dtdb::dtdb_cost);
    hide(xfacts);
    hide(crate::dtdb::rest_ok);
    hide(crate::xresult::xgraph_ok);
    hide(crate::declchecks::raw_graph_ok);
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let tt = crate::theorems::tree_sum(x, true);
    let l = clog(tt);
    let l1 = l + 1;
    let n0 = t.len() + b.max_size as nat + b.max_count as nat + 1;
    let g = lg(n0) + 1;
    let bw = crate::theorems::bind_work_of(sa, x);
    let rw = crate::theorems::ref_work_of(sa, x, b);
    let ol = o.len() as int;
    let rs = dtd_roots(d.sa, x);
    let dd = roots_with_refs(rs, rs.len() as int);
    let kk = switch_bindings(o, o.len() as int);
    let y = (tt + ol) * l1;
    let (x1, bs1) = choose|x1: Seq<u32>, bs1: Seq<int>| #[trigger] crate::declchecks::raw_graph_ok(&d.tr, rg, x1, bs1, d.ge.gnm@, d.tv@);
    lemma_xfacts(t, s, b, o, d, xg, bs, rg, x1, bs1);
    reveal(xfacts);
    lemma_ref_le(t, s, b, o, d, xg, rg, l);
    lemma_decl_le(t, s, b, o, d, xg, rg, l);
    lemma_limits_le(t, s, b, o, d, xg, rg, l);
    lemma_dtdb_le(t, s, b, l);
    lemma_log3(t, s, b);
    assert(d.sa == sa && (dtd_read_b(sa, pruvo_xml_spec::expansion::budget_lim(b), x) matches ReadB::Ok(o2, _, _) && o2 == o)) by {
        reveal(crate::dtdb::rest_ok);
    }
    assert(rw == (dd + kk) * (ol + x.len() + tt));
    assert(tt * l1 <= 3 * (tt * g) && 2 * (tt * g) <= bw * g && t.len() * l1 <= 3 * (n0 * g) && dd * y + kk * y <= 3 * (rw * g)
        && n0 <= n0 * g && bw <= bw * g && XR_C as nat * (n0 + bw + rw) * g == 32768 * (n0 * g) + 32768 * (bw * g) + 32768 * (rw
        * g)) by (nonlinear_arith)
        requires
            l1 <= 3 * g,
            g >= 1,
            2 * tt <= bw,
            t.len() <= n0,
            y == (tt + ol) * l1,
            rw == (dd + kk) * (ol + x.len() + tt),
            dd >= 0,
            kk >= 0,
            ol >= 0,
            tt >= 0,
            XR_C == 32768,
    ;
    assert(tt * (l + 1) == tt * l1 && t.len() * (l + 1) == t.len() * l1);
    assert((tt + o.len()) * (l + 1) == y);
}

} // verus!
