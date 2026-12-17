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
use pruvo_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_spec::entities::ge_decl_def;
#[cfg(verus_only)]
use pruvo_spec::entity_decl::p_entity_def;
#[cfg(verus_only)]
use pruvo_spec::expansion::{replacement_text, rt_of};
#[cfg(verus_only)]
use pruvo_spec::grammar::str;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::unique::{anything, atoms_ok, det2, lemma_markupdecl_det, starts};
#[cfg(verus_only)]
use pruvo_spec::params::DefaultRoot;
#[cfg(verus_only)]
use pruvo_spec::params::any_text;
#[cfg(verus_only)]
use pruvo_spec::params::{
    Read, dtd_read, dtd_read_at, dtd_roots, read_item, read_text, roots_item, roots_text,
};
#[cfg(verus_only)]
use pruvo_spec::params::{ReadB, dtd_read_b, first_item, measure_inc, read_item_b, read_text_b};
#[cfg(verus_only)]
use pruvo_spec::references::p_pe_reference;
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
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pruvo_spec::params::pe_rt_of(pre, n, r) {
            let r = pruvo_spec::params::pe_rt(pre, n);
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
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if sa && stack.len() == 0 && !pruvo_spec::params::pe_binds(own, n, pruvo_spec::entity_decl::p_pe_def()) {
        } else if exists|r: Seq<u32>| pruvo_spec::params::pe_rt_of(pre, n, r) {
            let r = pruvo_spec::params::pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                lemma_roots_text_le((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), r);
                reveal_strlit(" ");
            }
        }
    } else if cut && pruvo_spec::params::entity_or_attlist_decl()(it) {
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

} // verus!
