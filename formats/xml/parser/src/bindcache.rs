//! Bind's cache (decision 0019, section 1): when a reading of a parameter entity's replacement text
//! made earlier reads the same in the current state, so that Bind need not read it again. The
//! lemmas of `interp::bind` (cache, internal agreement, stack avoidance, fuel) give it here in the
//! form Bind uses.

#[cfg(verus_only)]
use crate::bind::Tables;
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::bind::{NONE, count_set, node_name, tables_ok, tables_ok_s};
#[cfg(verus_only)]
use crate::skeleton::Part;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::str;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::fuel::{closed, fam, good, stack_ok};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{Read, pe_rt, read_text};
use vstd::prelude::*;

verus! {

/// After more atoms, a name bound to an internal entity stays bound the same, and a declared one
/// stays declared.
pub proof fn lemma_prefix_ires(a: Seq<u32>, b: Seq<u32>, n: Seq<u32>)
    requires
        atoms(a),
        atoms(b),
    ensures
        declares(a, n) ==> declares(a + b, n),
        declares(a, n) ==> ires(a + b, n) == ires(a, n),
        ires(a, n) is Some ==> declares(a, n),
{
    lemma_ires_cat(a, b, n);
}

/// `p1 + w` declares at least what `p1` does.
pub proof fn lemma_dom_le_prefix(p1: Seq<u32>, w: Seq<u32>)
    requires
        atoms(p1),
        atoms(w),
    ensures
        dom_le(p1, p1 + w),
{
    assert forall|n: Seq<u32>| #[trigger] declares(p1, n) implies declares(p1 + w, n) by {
        lemma_prefix_ires(p1, w, n);
    }
}

/// **Reuse.** A successful reading `Ok(o, cut1)` of `r` from `p1` on the stack `st1` (fuel `g1`)
/// reads the same from `p2 = p1 + o + ex` on the stack `st2`, at any fuel `g` large enough, when
/// the extra names of `st2` lead back to `st1` and either the reading met no hole (`strict`) or
/// `p1` and `p2` bind the same names to the same internal entities.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_reuse(
    sa: bool,
    g1: nat,
    g: nat,
    p1: Seq<u32>,
    o: Seq<u32>,
    ex: Seq<u32>,
    own: Seq<u32>,
    cut0: bool,
    cut1: bool,
    st1: Seq<Seq<u32>>,
    st2: Seq<Seq<u32>>,
    r: Seq<u32>,
    fa: Set<Seq<u32>>,
    avoid: Set<Seq<u32>>,
    strict: bool,
)
    requires
        read_text(g1, sa, p1, Seq::empty(), cut0, st1, r) == Read::Ok(o, cut1),
        atoms(p1),
        atoms(ex),
        st1.len() > 0,
        st2.len() > 0,
        closed(fa),
        good(p1, fa),
        stack_ok(st1, fa),
        fam(r).subset_of(fa),
        g + st1.len() > fa.len(),
        stacks_ok(st1, st2, avoid),
        leads(p1 + o + ex, avoid, st1),
        strict ==> clean_text(g1, sa, p1, Seq::empty(), cut0, st1, r, Set::empty(), true),
        !strict ==> int_agree(p1, p1 + o + ex),
    ensures
        read_text(g, sa, p1 + o + ex, own, cut0, st2, r) == Read::Ok(o, cut1),
{
    let p2 = p1 + o + ex;
    let e = Seq::<u32>::empty();
    pruvo_xml_spec::interp::fuel::lemma_text_fuel(g, sa, p1, e, cut0, st1, r, fa);
    lemma_fuel_free(g1, g, sa, p1, e, cut0, st1, r);
    lemma_text_atoms(g, sa, p1, e, cut0, st1, r);
    lemma_atoms_cat2(p1, o);
    lemma_atoms_cat2(p1 + o, ex);
    if strict {
        lemma_clean_fuel_text(g1, g, sa, p1, e, cut0, st1, r, Set::empty(), true);
        lemma_clean_avoid_text(g, sa, p1, e, cut0, st1, r, p2, ex, avoid);
        lemma_cache_text(g, sa, p1, p2, e, cut0, st1, st2, r, avoid, ex);
    } else {
        lemma_atoms_cat2(o, ex);
        assert(p2 =~= p1 + (o + ex));
        lemma_dom_le_prefix(p1, o + ex);
        assert forall|n: Seq<u32>| #[trigger] ires(p1 + o, n) is Some implies ires(p1, n) is Some by {
            lemma_prefix_ires(p1 + o, ex, n);
        }
        assert forall|a: Seq<u32>| #[trigger] internal(p2, a) implies ires(p1, a) == ires(p2, a) by {}
        lemma_clean_empty_text(g, sa, p1, e, cut0, st1, r);
        lemma_clean_avoid_gen_text(g, sa, p1, e, cut0, st1, r, p2, avoid);
        lemma_int_agree_text(g, sa, p1, p2, e, cut0, st1, st2, r, avoid);
    }
    lemma_frame_text(g, sa, p1, p2, e, cut0, st1, st2, r);
    lemma_own_text(g, sa, p2, e, own, cut0, st2, r);
}

// --- The stack chain ----------------------------------------------------------------------------

/// The stack's names are bound to internal entities, each including the next (its replacement text
/// refers to it), and `t`, the text being read, is the top's replacement text.
pub open spec fn chain_ok(pre: Seq<u32>, stack: Seq<Seq<u32>>, t: Seq<u32>) -> bool {
    &&& forall|j: int| 0 <= j < stack.len() ==> #[trigger] ires(pre, stack[j]) is Some
    &&& forall|j: int| 0 <= j < stack.len() - 1 ==> refers(ires(pre, #[trigger] stack[j])->Some_0, stack[j + 1])
    &&& stack.len() > 0 ==> t == ires(pre, stack.last())->Some_0
}

/// The chain holds after more atoms.
pub proof fn lemma_chain_grow(pre: Seq<u32>, w: Seq<u32>, stack: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        atoms(pre),
        atoms(w),
        chain_ok(pre, stack, t),
    ensures
        chain_ok(pre + w, stack, t),
{
    assert forall|j: int| 0 <= j < stack.len() implies ires(pre + w, #[trigger] stack[j]) == ires(pre, stack[j]) by {
        lemma_prefix_ires(pre, w, stack[j]);
    }
    if stack.len() > 0 {
        assert(ires(pre + w, stack[stack.len() - 1]) == ires(pre, stack[stack.len() - 1]));
    }
}

/// Including the entity `nn` that `t` refers to, whose replacement text is `r`, extends the chain.
pub proof fn lemma_chain_include(pre: Seq<u32>, stack: Seq<Seq<u32>>, t: Seq<u32>, nn: Seq<u32>, r: Seq<u32>)
    requires
        chain_ok(pre, stack, t),
        stack.len() > 0 ==> refers(t, nn),
        ires(pre, nn) == Some(r),
    ensures
        chain_ok(pre, stack.push(nn), r),
{
    hide(refers);
    hide(ires);
    hide(pruvo_xml_spec::params::pe_first);
    let s2 = stack.push(nn);
    assert forall|j: int| 0 <= j < s2.len() implies #[trigger] ires(pre, s2[j]) is Some by {
        if j < stack.len() {
            assert(s2[j] == stack[j]);
        }
    }
    assert forall|j: int| 0 <= j < s2.len() - 1 implies refers(ires(pre, #[trigger] s2[j])->Some_0, s2[j + 1]) by {
        assert(s2[j] == stack[j]);
        if j + 1 < stack.len() {
            assert(s2[j + 1] == stack[j + 1]);
        } else {
            assert(stack.last() == stack[j]);
        }
    }
}

/// A name bound to an internal entity is internal, with that replacement text.
pub proof fn lemma_internal_of(pre: Seq<u32>, n: Seq<u32>)
    requires
        ires(pre, n) is Some,
    ensures
        internal(pre, n),
        pe_rt(pre, n) == ires(pre, n)->Some_0,
{
    lemma_ires_of(pre, n);
}

/// A chain through `a`.
proof fn lemma_chain_intro(k: nat, now: Seq<u32>, t: Seq<u32>, st: Seq<Seq<u32>>, a: Seq<u32>)
    requires
        refers(t, a),
        internal(now, a),
        st.contains(a) || k > 0 && chain((k - 1) as nat, now, pe_rt(now, a), st),
    ensures
        chain(k, now, t, st),
{
}

/// Leaving the replacement text of the stack's last name: the chain holds for the stack without
/// it, the text being read again the replacement text of the stack's new last name.
pub proof fn lemma_chain_pop(pre: Seq<u32>, stack: Seq<Seq<u32>>, nn: Seq<u32>, r: Seq<u32>, tp: Seq<u32>)
    requires
        chain_ok(pre, stack.push(nn), r),
        stack.len() > 0 ==> ires(pre, stack.last()) == Some(tp),
    ensures
        chain_ok(pre, stack, tp),
{
    let s2 = stack.push(nn);
    assert forall|j: int| 0 <= j < stack.len() implies #[trigger] ires(pre, stack[j]) is Some by {
        assert(s2[j] == stack[j]);
    }
    assert forall|j: int| 0 <= j < stack.len() - 1 implies refers(ires(pre, #[trigger] stack[j])->Some_0, stack[j + 1]) by {
        assert(s2[j] == stack[j]);
        assert(s2[j + 1] == stack[j + 1]);
    }
}

/// From the name at `j` up, each name of the stack leads, after `pre`, to the stack `st1` that
/// holds `nn`, the name the top's text refers to.
proof fn lemma_chain_at(pre: Seq<u32>, stack: Seq<Seq<u32>>, t: Seq<u32>, nn: Seq<u32>, st1: Seq<Seq<u32>>, j: int)
    requires
        chain_ok(pre, stack, t),
        stack.len() > 0 ==> refers(t, nn),
        ires(pre, nn) is Some,
        st1.contains(nn),
        0 <= j < stack.len(),
    ensures
        internal(pre, stack[j]),
        chain((stack.len() - 1 - j) as nat, pre, pe_rt(pre, stack[j]), st1),
    decreases stack.len() - j,
{
    hide(refers);
    hide(chain);
    hide(pe_rt);
    hide(ires);
    hide(internal);
    hide(pruvo_xml_spec::params::pe_first);
    lemma_internal_of(pre, stack[j]);
    lemma_internal_of(pre, nn);
    let k = (stack.len() - 1 - j) as nat;
    if j == stack.len() - 1 {
        assert(stack.last() == stack[j]);
        lemma_chain_intro(k, pre, pe_rt(pre, stack[j]), st1, nn);
    } else {
        lemma_chain_at(pre, stack, t, nn, st1, j + 1);
        let a = stack[j + 1];
        assert(refers(ires(pre, stack[j])->Some_0, a));
        lemma_chain_intro(k, pre, pe_rt(pre, stack[j]), st1, a);
    }
}

/// **Stacks of a reuse.** Every name of the current stack leads to a cached stack `st1` holding the
/// name `nn` read now, and the current stack with `nn` pushed agrees with `st1` but for them.
pub proof fn lemma_chain_leads(pre: Seq<u32>, stack: Seq<Seq<u32>>, t: Seq<u32>, nn: Seq<u32>, st1: Seq<Seq<u32>>)
    requires
        chain_ok(pre, stack, t),
        stack.len() > 0 ==> refers(t, nn),
        ires(pre, nn) is Some,
        st1.contains(nn),
    ensures
        leads(pre, stack.to_set(), st1),
        stacks_ok(st1, stack.push(nn), stack.to_set()),
{
    hide(refers);
    hide(chain);
    hide(pe_rt);
    hide(ires);
    hide(pruvo_xml_spec::params::pe_first);
    assert forall|y: Seq<u32>| #[trigger] stack.to_set().contains(y) implies internal(pre, y) && exists|k: nat| chain(k, pre, pe_rt(pre, y), st1) by {
        let j = choose|j: int| 0 <= j < stack.len() && stack[j] == y;
        lemma_chain_at(pre, stack, t, nn, st1, j);
    }
    assert forall|n: Seq<u32>| #[trigger] stack.push(nn).contains(n) implies st1.contains(n) || stack.to_set().contains(n) by {
        let j = choose|j: int| 0 <= j < stack.push(nn).len() && stack.push(nn)[j] == n;
        if j < stack.len() {
            assert(stack[j] == n);
        }
    }
}

// --- Declarations after the cutoff ----------------------------------------------------------------

/// A parameter-entity declaration of the internal subset (a `markupdecl` without parameter-entity
/// references) is an entity declaration, which the reading skips after the cutoff (§5.1).
pub proof fn lemma_pdecl_skipped(w: Seq<u32>, n: Seq<u32>)
    requires
        crate::pedecl::pdecl(w, n),
        pruvo_xml_spec::dtd::markupdecl_without_pe()(w),
    ensures
        pruvo_xml_spec::params::entity_or_attlist_decl()(w),
{
    pruvo_xml_spec::interp::fuel::lemma_pdd_markupdecl(w, n, pruvo_xml_spec::entity_decl::p_pe_def());
    pruvo_xml_spec::interp::unique::lemma_markupdecl_prefixes();
    assert(pruvo_xml_spec::entity_decl::p_entity_decl()(w));
    assert(w[1] == 0x21 && w[2] == 0x45 && w[3] == 0x4E);
    if pruvo_xml_spec::element_decl::p_element_decl()(w) {
        assert(w[3] == 0x4C);
    }
    if pruvo_xml_spec::notation::p_notation_decl()(w) {
        assert(w[2] == 0x4E);
    }
    if pruvo_xml_spec::pi::p_pi()(w) {
        assert(w[1] == 0x3F);
    }
    if pruvo_xml_spec::comment::p_comment()(w) {
        assert(w[2] == 0x2D);
    }
}

// --- The cache ----------------------------------------------------------------------------------

/// The cached reading of a node: whether there is one (`has`), whether it met no hole (`strict`),
/// the number of internal bindings and the cutoff flag it started from (`epoch0`, `cut0`), and the
/// cutoff flag it ended with (`cut1`).
///
/// `strict` is set by a fixed rule, not by watching the reading (`entry_ok`). Without
/// `standalone='yes'` a reading is strict when it did not end cut off (`cut1`). With
/// `standalone='yes'` it is strict when the node's text has no parameter-entity reference at all.
/// That is narrower than decision 0019, section 1, which reuses in any state every reading without
/// holes: a text whose references all lead to texts without holes is not marked strict, so its
/// reading is used again only while no internal binding has been added (`epoch0`) and is read
/// anew otherwise. Those extra readings stay within the bound: `rbound` allows at most `m + 2`
/// reads (`m` the number of nodes) of a node with references in a standalone document, the
/// `(m + 2) · R` term of `bind_work`, and at most two of any other node.
pub struct Entry {
    pub has: bool,
    pub strict: bool,
    pub epoch0: usize,
    pub cut0: bool,
    pub cut1: bool,
}

/// A recorded reading: where it started, what it emitted, its stack and its fuel.
pub type Rec = (Seq<u32>, Seq<u32>, Seq<Seq<u32>>, nat);

/// The cache, by node: the entries, and for each, the reading it records (where it started, what
/// it emitted, its stack and its fuel) and the number of times the node was read.
pub struct Cache {
    pub ent: Vec<Entry>,
    pub recs: Ghost<Seq<Rec>>,
    pub reads: Ghost<Seq<nat>>,
}

/// Node `c` has a reference among its items.
pub open spec fn node_refs(tr: &Tree, c: int) -> bool {
    &&& tr.infos@[c].ok
    &&& exists|z: int| 0 <= z < tr.infos@[c].items@.len() && #[trigger] tr.infos@[c].items@[z].kind == Part::PERef
}

/// The number of names of `nm` bound to internal entities after `p`.
pub open spec fn count_int(p: Seq<u32>, nm: Seq<Seq<u32>>) -> nat
    decreases nm.len(),
{
    if nm.len() == 0 {
        0
    } else {
        count_int(p, nm.drop_last()) + (if ires(p, nm.last()) is Some {
            1nat
        } else {
            0
        })
    }
}

/// The tables count the internal bindings.
pub proof fn lemma_count_int_eq(pi: Seq<usize>, p: Seq<u32>, nm: Seq<Seq<u32>>)
    requires
        pi.len() == nm.len(),
        forall|i: int| 0 <= i < nm.len() ==> (#[trigger] pi[i] != NONE) == (ires(p, nm[i]) is Some),
    ensures
        count_set(pi) == count_int(p, nm),
    decreases nm.len(),
{
    if nm.len() > 0 {
        let l = nm.len() - 1;
        assert(pi[l] != NONE == (ires(p, nm[l]) is Some));
        assert forall|i: int| 0 <= i < nm.drop_last().len() implies (#[trigger] pi.drop_last()[i] != NONE) == (ires(
            p,
            nm.drop_last()[i],
        ) is Some) by {
            assert(pi.drop_last()[i] == pi[i]);
        }
        lemma_count_int_eq(pi.drop_last(), p, nm.drop_last());
    }
}

/// More internal bindings count more; as many, then the same names.
pub proof fn lemma_count_int_le(p1: Seq<u32>, p2: Seq<u32>, nm: Seq<Seq<u32>>)
    requires
        forall|i: int| 0 <= i < nm.len() && (#[trigger] ires(p1, nm[i]) is Some) ==> ires(p2, nm[i]) is Some,
    ensures
        count_int(p1, nm) <= count_int(p2, nm),
        count_int(p1, nm) == count_int(p2, nm) ==> forall|i: int|
            0 <= i < nm.len() && (#[trigger] ires(p2, nm[i]) is Some) ==> ires(p1, nm[i]) is Some,
    decreases nm.len(),
{
    hide(ires);
    hide(pruvo_xml_spec::params::pe_first);
    if nm.len() > 0 {
        let l = nm.len() - 1;
        let d = nm.drop_last();
        assert forall|i: int| 0 <= i < d.len() && (#[trigger] ires(p1, d[i]) is Some) implies ires(p2, d[i]) is Some by {
            assert(d[i] == nm[i]);
        }
        lemma_count_int_le(p1, p2, d);
        assert(ires(p1, nm[l]) is Some ==> ires(p2, nm[l]) is Some);
        assert(nm.last() == nm[l]);
        if count_int(p1, nm) == count_int(p2, nm) {
            assert forall|i: int| 0 <= i < nm.len() && (#[trigger] ires(p2, nm[i]) is Some) implies ires(p1, nm[i]) is Some by {
                if i < l {
                    assert(d[i] == nm[i]);
                }
            }
        }
    }
}

/// With as many internal bindings after `p1 + w` as after `p1`, both bind the same names to the
/// same internal entities.
pub proof fn lemma_epoch_agree(p1: Seq<u32>, w: Seq<u32>, nm: Seq<Seq<u32>>)
    requires
        atoms(p1),
        atoms(w),
        count_int(p1, nm) == count_int(p1 + w, nm),
        forall|n: Seq<u32>| #[trigger] declares(p1 + w, n) ==> exists|i: int| 0 <= i < nm.len() && nm[i] == n,
    ensures
        int_agree(p1, p1 + w),
{
    let p2 = p1 + w;
    lemma_atoms_cat2(p1, w);
    pruvo_xml_spec::interp::bind::lemma_atoms_empty();
    assert forall|n: Seq<u32>| #[trigger] ires(p1, n) is Some implies ires(p2, n) == ires(p1, n) by {
        lemma_prefix_ires(p1, w, n);
    }
    assert forall|i: int| 0 <= i < nm.len() && (#[trigger] ires(p1, nm[i]) is Some) implies ires(p2, nm[i]) is Some by {}
    lemma_count_int_le(p1, p2, nm);
    assert forall|n: Seq<u32>| #[trigger] ires(p1, n) == ires(p2, n) by {
        lemma_prefix_ires(p1, w, n);
        lemma_prefix_ires(p2, Seq::empty(), n);
        if ires(p1, n) is None && ires(p2, n) is Some {
            let i = choose|i: int| 0 <= i < nm.len() && nm[i] == n;
            assert(ires(p2, nm[i]) is Some);
        }
    }
}

/// Appending atoms that declare nothing new leaves the tables right.
pub proof fn lemma_tables_known(
    tb: &Tables,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    w: Seq<u32>,
)
    requires
        tables_ok(tb, pre, own, stack, nm, tv),
        atoms(w),
        forall|n: Seq<u32>| #[trigger] declares(w, n) ==> declares(pre, n),
    ensures
        tables_ok(tb, pre + w, own, stack, nm, tv),
        forall|n: Seq<u32>| #[trigger] ires(pre + w, n) == ires(pre, n),
{
    reveal(tables_ok_s);
    assert forall|n: Seq<u32>| ires(pre + w, n) == ires(pre, n) && #[trigger] declares(pre + w, n) == declares(pre, n) by {
        lemma_ires_cat(pre, w, n);
    }
    assert forall|n: Seq<u32>| #[trigger] ires(pre + w, n) == ires(pre, n) by {
        lemma_ires_cat(pre, w, n);
    }
    lemma_atoms_cat2(pre, w);
}

/// What `o` declares, `p1 + o + ex` declares.
pub proof fn lemma_declared_in(p1: Seq<u32>, o: Seq<u32>, ex: Seq<u32>)
    requires
        atoms(p1),
        atoms(o),
        atoms(ex),
    ensures
        forall|n: Seq<u32>| #[trigger] declares(o, n) ==> declares(p1 + o + ex, n),
{
    lemma_atoms_cat2(p1, o);
    assert forall|n: Seq<u32>| #[trigger] declares(o, n) implies declares(p1 + o + ex, n) by {
        lemma_ires_cat(p1, o, n);
        lemma_ires_cat(p1 + o, ex, n);
    }
}

/// The entry of node `c` is right in the state `(pre, epoch, cut)`, and node `c` was read `rd`
/// times: once, again after the cutoff, and, for a node with references in a standalone document,
/// once more for each internal binding made since.
pub open spec fn entry_ok(
    tr: &Tree,
    e: Entry,
    r: (Seq<u32>, Seq<u32>, Seq<Seq<u32>>, nat),
    rd: nat,
    c: int,
    pre: Seq<u32>,
    epoch: nat,
    cut: bool,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
) -> bool {
    let (p1, o, st1, g1) = r;
    &&& !e.has ==> rd == 0
    &&& e.has ==> {
        &&& read_text(g1, sa, p1, Seq::empty(), e.cut0, st1, tv[c]) == Read::Ok(o, e.cut1)
        &&& atoms(p1)
        &&& atoms(o)
        &&& exists|ex: Seq<u32>| #[trigger] atoms(ex) && pre == p1 + o + ex
        &&& good(p1, fa)
        &&& stack_ok(st1, fa)
        &&& st1.len() > 0
        &&& st1.contains(node_name(tr, tv, c))
        &&& fam(tv[c]).subset_of(fa)
        &&& e.strict ==> clean_text(g1, sa, p1, Seq::empty(), e.cut0, st1, tv[c], Set::empty(), true)
        &&& e.strict == ((sa && !node_refs(tr, c)) || (!sa && !e.cut1))
        &&& e.epoch0 == count_int(p1, nm)
        &&& e.epoch0 <= epoch
        &&& e.cut0 ==> e.cut1
        &&& e.cut1 ==> cut
        &&& !sa && e.cut0 ==> e.epoch0 == epoch
        &&& rd <= 1 + (if e.cut0 {
            1nat
        } else {
            0
        }) + (if sa && node_refs(tr, c) {
            e.epoch0 as nat
        } else {
            0
        })
    }
}

/// Every entry of the cache is right in the state `(pre, epoch, cut)` (`entry_ok`).
#[verifier::opaque]
pub open spec fn cache_ok(
    tr: &Tree,
    ca: &Cache,
    pre: Seq<u32>,
    epoch: nat,
    cut: bool,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
) -> bool {
    &&& ca.ent@.len() == tv.len()
    &&& ca.recs@.len() == tv.len()
    &&& ca.reads@.len() == tv.len()
    &&& forall|c: int|
        0 <= c < tv.len() ==> entry_ok(tr, #[trigger] ca.ent@[c], ca.recs@[c], ca.reads@[c], c, pre, epoch, cut, sa, tv, nm, fa)
}

/// The cache stays right as the reading goes on: more atoms, more internal bindings (none after
/// the cutoff without `standalone='yes'`), the cutoff flag only set.
pub proof fn lemma_cache_step(
    tr: &Tree,
    ca: &Cache,
    pre: Seq<u32>,
    w: Seq<u32>,
    epoch: nat,
    epoch2: nat,
    cut: bool,
    cut2: bool,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        cache_ok(tr, ca, pre, epoch, cut, sa, tv, nm, fa),
        atoms(w),
        epoch <= epoch2,
        cut ==> cut2,
        !sa && cut ==> epoch2 == epoch,
    ensures
        cache_ok(tr, ca, pre + w, epoch2, cut2, sa, tv, nm, fa),
{
    reveal(cache_ok);
    assert forall|c: int| 0 <= c < tv.len() implies entry_ok(
        tr,
        #[trigger] ca.ent@[c],
        ca.recs@[c],
        ca.reads@[c],
        c,
        pre + w,
        epoch2,
        cut2,
        sa,
        tv,
        nm,
        fa,
    ) by {
        assert(entry_ok(tr, ca.ent@[c], ca.recs@[c], ca.reads@[c], c, pre, epoch, cut, sa, tv, nm, fa));
        let (p1, o, st1, g1) = ca.recs@[c];
        if ca.ent@[c].has {
            let ex = choose|ex: Seq<u32>| #[trigger] atoms(ex) && pre == p1 + o + ex;
            lemma_atoms_cat2(ex, w);
            assert(pre + w =~= p1 + o + (ex + w));
        }
    }
}

/// **Using an entry.** When the entry of node `c`, the replacement text of `nn`, which the text `t`
/// being read refers to, started from the current cutoff flag and either met no hole or saw as
/// many internal bindings as there are now, reading `c` now emits what it recorded and ends with
/// its cutoff flag (`lemma_reuse`). What it emits declares nothing new.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_cache_use(
    tr: &Tree,
    ca: &Cache,
    c: int,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    t: Seq<u32>,
    nn: Seq<u32>,
    g: nat,
    epoch: nat,
    cut: bool,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        cache_ok(tr, ca, pre, epoch, cut, sa, tv, nm, fa),
        0 <= c < tv.len(),
        ca.ent@[c].has,
        ca.ent@[c].cut0 == cut,
        ca.ent@[c].strict || ca.ent@[c].epoch0 == epoch,
        atoms(pre),
        epoch == count_int(pre, nm),
        forall|n: Seq<u32>| #[trigger] declares(pre, n) ==> exists|i: int| 0 <= i < nm.len() && nm[i] == n,
        chain_ok(pre, stack, t),
        refers(t, nn),
        ires(pre, nn) == Some(tv[c]),
        node_name(tr, tv, c) == nn,
        closed(fa),
        g >= fa.len(),
    ensures
        read_text(g, sa, pre + str(" "), own, cut, stack.push(nn), tv[c]) == Read::Ok(ca.recs@[c].1, ca.ent@[c].cut1),
        atoms(ca.recs@[c].1),
        forall|n: Seq<u32>| #[trigger] declares(ca.recs@[c].1, n) ==> declares(pre, n),
        forall|n: Seq<u32>| #[trigger] crate::gebinds::ge_declares(ca.recs@[c].1, n) ==> crate::gebinds::ge_declares(pre, n),
{
    hide(read_text);
    hide(clean_text);
    hide(pruvo_xml_spec::params::pe_first);
    hide(refers);
    hide(chain);
    hide(leads);
    hide(ires);
    hide(good);
    hide(stack_ok);
    reveal(cache_ok);
    let e = ca.ent@[c];
    let (p1, o, st1, g1) = ca.recs@[c];
    assert(entry_ok(tr, e, ca.recs@[c], ca.reads@[c], c, pre, epoch, cut, sa, tv, nm, fa));
    let ex = choose|ex: Seq<u32>| #[trigger] atoms(ex) && pre == p1 + o + ex;
    let sp = str(" ");
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(sp[0] == 0x20);
    crate::bind::lemma_after_spaces(pre, sp, nn);
    lemma_atoms_cat2(ex, sp);
    let p2 = pre + sp;
    assert(p2 =~= p1 + o + (ex + sp));
    lemma_chain_grow(pre, sp, stack, t);
    lemma_chain_leads(p2, stack, t, nn, st1);
    if !e.strict {
        lemma_atoms_cat2(o, ex);
        assert(pre =~= p1 + (o + ex));
        lemma_epoch_agree(p1, o + ex, nm);
        assert forall|n: Seq<u32>| #[trigger] ires(p1, n) == ires(p2, n) by {
            crate::bind::lemma_after_spaces(pre, sp, n);
        }
    }
    lemma_reuse(sa, g1, g, p1, o, ex + sp, own, cut, e.cut1, st1, stack.push(nn), tv[c], fa, stack.to_set(), e.strict);
    lemma_declared_in(p1, o, ex);
    crate::getab::lemma_ge_declared_in(p1, o, ex);
}

/// **A new entry.** After a fresh reading of node `c` (the replacement text of `nn`), taken because
/// its old entry could not be used, from `p1 = pre + " "` on the stack `st1`, emitting `o`: its
/// entry is right in the state after it, and the node has been read once more within the bound.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_entry_new(
    tr: &Tree,
    e: Entry,
    r: (Seq<u32>, Seq<u32>, Seq<Seq<u32>>, nat),
    rd: nat,
    c: int,
    pre: Seq<u32>,
    epoch: nat,
    cut: bool,
    own: Seq<u32>,
    st1: Seq<Seq<u32>>,
    g1: nat,
    o: Seq<u32>,
    epoch1: nat,
    cut1: bool,
    refs: bool,
    ne: Entry,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        entry_ok(tr, e, r, rd, c, pre, epoch, cut, sa, tv, nm, fa),
        !(e.has && e.cut0 == cut && (e.strict || e.epoch0 == epoch)),
        atoms(pre),
        read_text(g1, sa, pre + str(" "), own, cut, st1, tv[c]) == Read::Ok(o, cut1),
        good(pre, fa),
        stack_ok(st1, fa),
        st1.len() > 0,
        st1.contains(node_name(tr, tv, c)),
        fam(tv[c]).subset_of(fa),
        refs == node_refs(tr, c),
        refs ==> tr.infos@[c].ok,
        !refs && tr.infos@[c].ok ==> forall|a: Seq<u32>| !#[trigger] refers(tv[c], a),
        !tr.infos@[c].ok ==> !wfc_pes_in_internal_subset()(tv[c]),
        epoch == count_int(pre, nm),
        epoch <= epoch1,
        !sa && cut ==> epoch1 == epoch,
        ne.has,
        ne.strict == ((sa && !refs) || (!sa && !cut1)),
        ne.epoch0 as nat == epoch,
        ne.cut0 == cut,
        ne.cut1 == cut1,
    ensures
        entry_ok(tr, ne, (pre + str(" "), o, st1, g1), rd + 1, c, pre + str(" ") + o, epoch1, cut1, sa, tv, nm, fa),
{
    let sp = str(" ");
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(sp[0] == 0x20);
    let p1 = pre + sp;
    let e0 = Seq::<u32>::empty();
    lemma_own_text(g1, sa, p1, own, e0, cut, st1, tv[c]);
    assert forall|n: Seq<u32>| #[trigger] ires(p1, n) == ires(pre, n) by {
        crate::bind::lemma_after_spaces(pre, sp, n);
    }
    assert forall|i: int| 0 <= i < nm.len() && (#[trigger] ires(p1, nm[i]) is Some) implies ires(pre, nm[i]) is Some by {}
    assert forall|i: int| 0 <= i < nm.len() && (#[trigger] ires(pre, nm[i]) is Some) implies ires(p1, nm[i]) is Some by {}
    lemma_count_int_le(p1, pre, nm);
    lemma_count_int_le(pre, p1, nm);
    crate::bind::lemma_after_spaces(pre, sp, Seq::empty());
    lemma_atoms_cat2(pre, sp);
    lemma_text_atoms(g1, sa, p1, e0, cut, st1, tv[c]);
    pruvo_xml_spec::interp::bind::lemma_atoms_empty();
    assert(p1 + o =~= p1 + o + e0);
    pruvo_xml_spec::interp::fuel::lemma_good_space(fa);
    pruvo_xml_spec::interp::fuel::lemma_good_cat(pre, sp, fa);
    crate::bind::lemma_cut_mono_text(g1, sa, p1, e0, cut, st1, tv[c]);
    if ne.strict {
        if sa {
            if tr.infos@[c].ok {
                crate::bind::lemma_noref_clean(g1, sa, p1, e0, cut, st1, tv[c], Set::empty(), true);
            } else {
                assert(clean_text(g1, sa, p1, e0, cut, st1, tv[c], Set::empty(), true));
            }
        } else {
            crate::bind::lemma_nonsa_strict_text(g1, p1, e0, cut, st1, tv[c]);
        }
    }
}

/// The entry of node `c` in a right cache.
pub proof fn lemma_cache_at(
    tr: &Tree,
    ca: &Cache,
    c: int,
    pre: Seq<u32>,
    epoch: nat,
    cut: bool,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        cache_ok(tr, ca, pre, epoch, cut, sa, tv, nm, fa),
        0 <= c < tv.len(),
    ensures
        entry_ok(tr, ca.ent@[c], ca.recs@[c], ca.reads@[c], c, pre, epoch, cut, sa, tv, nm, fa),
        ca.ent@.len() == tv.len(),
        ca.recs@.len() == tv.len(),
        ca.reads@.len() == tv.len(),
{
    reveal(cache_ok);
}

/// Replacing the entry of node `c` by a right one keeps the cache right.
pub proof fn lemma_cache_set(
    tr: &Tree,
    ca: &Cache,
    ca2: &Cache,
    c: int,
    pre: Seq<u32>,
    epoch: nat,
    cut: bool,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        cache_ok(tr, ca, pre, epoch, cut, sa, tv, nm, fa),
        0 <= c < tv.len(),
        ca2.ent@ == ca.ent@.update(c, ca2.ent@[c]),
        ca2.recs@ == ca.recs@.update(c, ca2.recs@[c]),
        ca2.reads@ == ca.reads@.update(c, ca2.reads@[c]),
        entry_ok(tr, ca2.ent@[c], ca2.recs@[c], ca2.reads@[c], c, pre, epoch, cut, sa, tv, nm, fa),
    ensures
        cache_ok(tr, ca2, pre, epoch, cut, sa, tv, nm, fa),
{
    reveal(cache_ok);
    assert forall|d: int| 0 <= d < tv.len() implies entry_ok(
        tr,
        #[trigger] ca2.ent@[d],
        ca2.recs@[d],
        ca2.reads@[d],
        d,
        pre,
        epoch,
        cut,
        sa,
        tv,
        nm,
        fa,
    ) by {
        if d != c {
            assert(ca2.ent@[d] == ca.ent@[d]);
            assert(ca2.recs@[d] == ca.recs@[d]);
            assert(ca2.reads@[d] == ca.reads@[d]);
            assert(entry_ok(tr, ca.ent@[d], ca.recs@[d], ca.reads@[d], d, pre, epoch, cut, sa, tv, nm, fa));
        }
    }
}

/// The cache's contents: entries, recorded readings, read counts.
pub type CView = (Seq<Entry>, Seq<(Seq<u32>, Seq<u32>, Seq<Seq<u32>>, nat)>, Seq<nat>);

/// The contents of `ca`.
pub open spec fn cview(ca: &Cache) -> CView {
    (ca.ent@, ca.recs@, ca.reads@)
}

/// A reading leaves alone the entries of the nodes whose names are on its stack.
pub open spec fn keeps_v(a: CView, b: CView, tr: &Tree, tv: Seq<Seq<u32>>, stack: Seq<Seq<u32>>) -> bool {
    &&& b.0.len() == a.0.len()
    &&& b.1.len() == a.1.len()
    &&& b.2.len() == a.2.len()
    &&& forall|c: int|
        0 <= c < tv.len() && #[trigger] stack.contains(node_name(tr, tv, c)) ==> b.0[c] == a.0[c] && b.1[c] == a.1[c] && b.2[c]
            == a.2[c]
}

/// `keeps_v` of two caches.
pub open spec fn keeps(a: &Cache, b: &Cache, tr: &Tree, tv: Seq<Seq<u32>>, stack: Seq<Seq<u32>>) -> bool {
    keeps_v(cview(a), cview(b), tr, tv, stack)
}

/// `keeps` through two readings when the second's stack has all of the first's names.
pub proof fn lemma_keeps_trans(a: CView, b: CView, c: CView, tr: &Tree, tv: Seq<Seq<u32>>, s1: Seq<Seq<u32>>, s2: Seq<Seq<u32>>)
    requires
        keeps_v(a, b, tr, tv, s1),
        keeps_v(b, c, tr, tv, s2),
        forall|n: Seq<u32>| #[trigger] s1.contains(n) ==> s2.contains(n),
    ensures
        keeps_v(a, c, tr, tv, s1),
{
}

/// Storing the entry of node `c`, whose name is not on `stack`, after a reading that kept the
/// entries of the names on `stack` and `nn`.
pub proof fn lemma_keeps_store(a: CView, b: CView, c2: CView, tr: &Tree, tv: Seq<Seq<u32>>, stack: Seq<Seq<u32>>, nn: Seq<u32>, c: int)
    requires
        keeps_v(a, b, tr, tv, stack.push(nn)),
        0 <= c < b.0.len(),
        c2.0 == b.0.update(c, c2.0[c]),
        c2.1 == b.1.update(c, c2.1[c]),
        c2.2 == b.2.update(c, c2.2[c]),
        node_name(tr, tv, c) == nn,
        !stack.contains(nn),
    ensures
        keeps_v(a, c2, tr, tv, stack),
{
    assert forall|n: Seq<u32>| #[trigger] stack.contains(n) implies stack.push(nn).contains(n) by {
        let j = choose|j: int| 0 <= j < stack.len() && stack[j] == n;
        assert(stack.push(nn)[j] == n);
    }
}

/// The tables count the internal bindings after `pre`, and number every name `pre` declares.
pub proof fn lemma_tables_count(
    tb: &Tables,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
)
    requires
        tables_ok(tb, pre, own, stack, nm, tv),
    ensures
        count_set(tb.pe_int@) == count_int(pre, nm),
        forall|n: Seq<u32>| #[trigger] declares(pre, n) ==> exists|i: int| 0 <= i < nm.len() && nm[i] == n,
        atoms(pre),
{
    reveal(tables_ok_s);
    lemma_count_int_eq(tb.pe_int@, pre, nm);
}

/// Stores the entry `ne`, recording the reading `r`, for node `c`, which has been read once more.
#[allow(clippy::too_many_arguments)]
pub(crate) fn store_entry(
    ca: &mut Cache,
    c: usize,
    ne: Entry,
    Ghost(r): Ghost<Rec>,
    _tr: &Tree,
    Ghost(pre): Ghost<Seq<u32>>,
    Ghost(epoch): Ghost<nat>,
    Ghost(cut): Ghost<bool>,
    Ghost(sa): Ghost<bool>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
)
    requires
        cache_ok(_tr, old(ca), pre, epoch, cut, sa, tv, nm, fa),
        c < tv.len(),
        entry_ok(_tr, ne, r, old(ca).reads@[c as int] + 1, c as int, pre, epoch, cut, sa, tv, nm, fa),
    ensures
        cache_ok(_tr, final(ca), pre, epoch, cut, sa, tv, nm, fa),
        final(ca).ent@ == old(ca).ent@.update(c as int, ne),
        final(ca).recs@ == old(ca).recs@.update(c as int, r),
        final(ca).reads@ == old(ca).reads@.update(c as int, old(ca).reads@[c as int] + 1),
        wt(final(ca), tv) == wt(old(ca), tv) + tv[c as int].len() + 1,
{
    proof {
        lemma_cache_at(_tr, ca, c as int, pre, epoch, cut, sa, tv, nm, fa);
    }
    ca.ent.set(c, ne);
    ca.recs = Ghost(ca.recs@.update(c as int, r));
    ca.reads = Ghost(ca.reads@.update(c as int, old(ca).reads@[c as int] + 1));
    proof {
        lemma_cache_set(_tr, old(ca), ca, c as int, pre, epoch, cut, sa, tv, nm, fa);
        lemma_wsum_inc(old(ca).reads@, tv, tv.len() as int, c as int);
    }
}

// --- The work ----------------------------------------------------------------------------------

/// The cost of a step of reading per unit of the potential `wt` (decision 0018, section 5).
pub const BIND_K: u64 = 1000;

/// The reads of the first `n` nodes, each weighed by its text's length plus one.
pub open spec fn wsum(rd: Seq<nat>, tv: Seq<Seq<u32>>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        wsum(rd, tv, n - 1) + rd[n - 1] * (tv[n - 1].len() + 1)
    }
}

/// The potential of a cache: every reading of a node so far, weighed by its text's length plus
/// one. A fresh reading of node `c` raises it by `tv[c].len() + 1`, which pays for the reading.
pub open spec fn wt(ca: &Cache, tv: Seq<Seq<u32>>) -> nat {
    wsum(ca.reads@, tv, tv.len() as int)
}

/// One more reading of node `c` adds its weight.
pub proof fn lemma_wsum_inc(rd: Seq<nat>, tv: Seq<Seq<u32>>, n: int, c: int)
    requires
        0 <= c < n <= rd.len(),
        n <= tv.len(),
    ensures
        wsum(rd.update(c, rd[c] + 1), tv, n) == wsum(rd, tv, n) + tv[c].len() + 1,
    decreases n,
{
    if n - 1 > c {
        lemma_wsum_inc(rd, tv, n - 1, c);
        assert(rd.update(c, rd[c] + 1)[n - 1] == rd[n - 1]);
    } else {
        lemma_wsum_same(rd, rd.update(c, rd[c] + 1), tv, n - 1);
        assert(rd.update(c, rd[c] + 1)[c] == rd[c] + 1);
        assert((rd[c] + 1) * (tv[c].len() + 1) == rd[c] * (tv[c].len() + 1) + tv[c].len() + 1) by (nonlinear_arith);
    }
}

/// Equal reads below `n`, equal sums.
pub proof fn lemma_wsum_same(a: Seq<nat>, b: Seq<nat>, tv: Seq<Seq<u32>>, n: int)
    requires
        forall|c: int| 0 <= c < n ==> a[c] == b[c],
    ensures
        wsum(a, tv, n) == wsum(b, tv, n),
    decreases n,
{
    if n > 0 {
        lemma_wsum_same(a, b, tv, n - 1);
    }
}

/// The read counts are within their bounds: none for the root, at most two for every other node,
/// and at most `m + 2` for a node with references in a standalone document (`entry_ok`).
pub open spec fn rbound(ca: &Cache, tr: &Tree, sa: bool, tv: Seq<Seq<u32>>) -> bool {
    &&& ca.reads@.len() == tv.len()
    &&& tv.len() > 0 ==> ca.reads@[0] == 0
    &&& forall|c: int|
        0 <= c < tv.len() ==> #[trigger] ca.reads@[c] <= 2 + (if sa && node_refs(tr, c) {
            tv.len()
        } else {
            0
        })
}

/// Distinct entries below `m`, none at 0: fewer than `m` are set.
pub proof fn lemma_count_inj(v: Seq<usize>, m: nat)
    requires
        m <= NONE,
        forall|i: int| 0 <= i < v.len() && #[trigger] v[i] != NONE ==> 0 < v[i] < m,
        forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && #[trigger] v[i] == #[trigger] v[j] && v[i] != NONE ==> i == j,
    ensures
        count_set(v) <= m,
    decreases m,
{
    if m == 0 {
        if count_set(v) > 0 {
            lemma_count_some(v);
        }
    } else if exists|i: int| 0 <= i < v.len() && v[i] == (m - 1) as usize {
        let i0 = choose|i: int| 0 <= i < v.len() && v[i] == (m - 1) as usize;
        let w = v.update(i0, NONE);
        crate::bind::lemma_count_set(w, i0, v[i0]);
        assert(w.update(i0, v[i0]) =~= v);
        lemma_count_inj(w, (m - 1) as nat);
    } else {
        lemma_count_inj(v, (m - 1) as nat);
    }
}

/// A set entry, when some are counted.
proof fn lemma_count_some(v: Seq<usize>)
    requires
        count_set(v) > 0,
    ensures
        exists|i: int| 0 <= i < v.len() && v[i] != NONE,
    decreases v.len(),
{
    if v.last() == NONE {
        lemma_count_some(v.drop_last());
        let i = choose|i: int| 0 <= i < v.drop_last().len() && v.drop_last()[i] != NONE;
        assert(v[i] == v.drop_last()[i]);
    } else {
        assert(v[v.len() - 1] != NONE);
    }
}

/// The weights of the nodes `1 .. n`: each text's length plus one.
pub open spec fn asum(tv: Seq<Seq<u32>>, n: int) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        asum(tv, n - 1) + tv[n - 1].len() + 1
    }
}

/// The lengths of the texts of the nodes `1 .. n` that have a reference: their part of `R`.
pub open spec fn bsum(tv: Seq<Seq<u32>>, n: int) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        bsum(tv, n - 1) + (if crate::theorems::has_pe_ref(tv[n - 1]) {
            tv[n - 1].len()
        } else {
            0
        })
    }
}

/// The potential is at most twice the weights, and in a standalone document `m` times more for
/// each text with a reference.
pub proof fn lemma_wsum_bound(rd: Seq<nat>, tr: &Tree, tv: Seq<Seq<u32>>, sa: bool, m: nat, n: int)
    requires
        0 <= n <= tv.len(),
        rd.len() == tv.len(),
        n > 0 ==> rd[0] == 0,
        forall|c: int| 0 <= c < tv.len() ==> #[trigger] rd[c] <= 2 + (if sa && node_refs(tr, c) {
            m
        } else {
            0
        }),
        forall|c: int| 1 <= c < tv.len() && #[trigger] node_refs(tr, c) ==> crate::theorems::has_pe_ref(tv[c]),
    ensures
        wsum(rd, tv, n) <= 2 * asum(tv, n) + (if sa {
            2 * m * bsum(tv, n)
        } else {
            0
        }),
    decreases n,
{
    if n > 1 {
        lemma_wsum_bound(rd, tr, tv, sa, m, n - 1);
        let c = n - 1;
        let l = tv[c].len();
        let x: nat = if sa && node_refs(tr, c) {
            m
        } else {
            0
        };
        assert(rd[c] <= 2 + x);
        assert(rd[c] * (l + 1) <= (2 + x) * (l + 1)) by (nonlinear_arith)
            requires
                rd[c] <= 2 + x,
        ;
        if sa && node_refs(tr, c) {
            assert(crate::theorems::has_pe_ref(tv[c]));
            assert(l >= 1);
            assert((2 + m) * (l + 1) <= 2 * (l + 1) + 2 * m * l) by (nonlinear_arith)
                requires
                    l >= 1,
            ;
            assert(2 * m * bsum(tv, n) == 2 * m * bsum(tv, n - 1) + 2 * m * l) by (nonlinear_arith)
                requires
                    bsum(tv, n) == bsum(tv, n - 1) + l,
            ;
        } else {
            assert(x == 0);
            assert((2 + x) * (l + 1) == 2 * (l + 1));
            if sa {
                assert(2 * m * bsum(tv, n - 1) <= 2 * m * bsum(tv, n)) by (nonlinear_arith)
                    requires
                        bsum(tv, n - 1) <= bsum(tv, n),
                ;
            }
        }
        assert(wsum(rd, tv, n) == wsum(rd, tv, n - 1) + rd[c] * (l + 1));
        assert(asum(tv, n) == asum(tv, n - 1) + l + 1);
    } else if n == 1 {
        assert(wsum(rd, tv, 0) == 0);
        assert(rd[0] * (tv[0].len() + 1) == 0);
        assert(wsum(rd, tv, 1) == wsum(rd, tv, 0) + rd[0] * (tv[0].len() + 1));
        assert(asum(tv, 1) == 0);
        assert(bsum(tv, 1) == 0);
    } else {
        assert(wsum(rd, tv, 0) == 0);
    }
}

/// The weights and the reference part, by the sums of `dtree`.
pub proof fn lemma_asum_lens(tv: Seq<Seq<u32>>, n: int)
    requires
        1 <= n <= tv.len(),
    ensures
        asum(tv, n) + tv[0].len() + 1 == crate::dtree::lens(tv.subrange(0, n)) + n,
        bsum(tv, n) + (if crate::theorems::has_pe_ref(tv[0]) {
            tv[0].len()
        } else {
            0
        }) == crate::dtree::rown(tv.subrange(0, n)),
    decreases n,
{
    let sn = tv.subrange(0, n);
    assert(sn.last() == tv[n - 1]);
    assert(crate::dtree::lens(sn) == crate::dtree::lens(sn.drop_last()) + tv[n - 1].len());
    assert(crate::dtree::rown(sn) == crate::dtree::rown(sn.drop_last()) + (if crate::theorems::has_pe_ref(tv[n - 1]) {
        tv[n - 1].len()
    } else {
        0
    }));
    if n > 1 {
        lemma_asum_lens(tv, n - 1);
        assert(sn.drop_last() =~= tv.subrange(0, n - 1));
        assert(asum(tv, n) == asum(tv, n - 1) + tv[n - 1].len() + 1);
    } else {
        assert(sn.drop_last() =~= Seq::<Seq<u32>>::empty());
        assert(crate::dtree::lens(Seq::<Seq<u32>>::empty()) == 0);
        assert(crate::dtree::rown(Seq::<Seq<u32>>::empty()) == 0);
        assert(asum(tv, 1) == 0);
        assert(bsum(tv, 1) == 0);
    }
}

/// The reads of a new cache weigh nothing.
pub proof fn lemma_wsum_zero(rd: Seq<nat>, tv: Seq<Seq<u32>>, n: int)
    requires
        forall|c: int| 0 <= c < n ==> rd[c] == 0,
    ensures
        wsum(rd, tv, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_wsum_zero(rd, tv, n - 1);
    }
}

/// **The total.** Bind's steps, from the parts: the tree (`c0`), the tables (`ci`) and the reading
/// (`nc`, within the potential `w` and the failure weight `d`), within four times `BIND_K` steps
/// per unit of `theorems::bind_work_of` and five times `BIND_K` more.
pub proof fn lemma_bind_total(
    sa: bool,
    s: nat,
    m: nat,
    xl: nat,
    r: nat,
    a: nat,
    w: nat,
    d: nat,
    c0: nat,
    ci: nat,
    nc: nat,
)
    requires
        nc <= (BIND_K as nat) * w + (BIND_K as nat) * (xl + 1) + (BIND_K as nat) * d,
        w <= 2 * a + (if sa {
            2 * m * r
        } else {
            0
        }),
        d == a + xl + 1,
        a + xl + 1 == s + m,
        m <= s + 1,
        xl <= s,
        c0 <= 660 * s + 1100 * m + 4 * xl + 64,
        ci <= 5 * s + 3 * m + 40,
    ensures
        c0 + ci + nc <= 4 * (BIND_K as nat) * (2 * s + (if sa {
            (m + 2) * r
        } else {
            0
        })) + 5 * (BIND_K as nat),
{
    let k = BIND_K as nat;
    assert(k == 1000);
    let pp: nat = if sa {
        m * r
    } else {
        0
    };
    let qq: nat = if sa {
        (m + 2) * r
    } else {
        0
    };
    assert(pp <= qq) by (nonlinear_arith)
        requires
            pp == (if sa {
                m * r
            } else {
                0
            }),
            qq == (if sa {
                (m + 2) * r
            } else {
                0
            }),
    ;
    assert(w <= 2 * a + 2 * pp) by (nonlinear_arith)
        requires
            w <= 2 * a + (if sa {
                2 * m * r
            } else {
                0
            }),
            pp == (if sa {
                m * r
            } else {
                0
            }),
    ;
    assert(nc <= k * (6 * s + 3) + 2 * k * pp) by (nonlinear_arith)
        requires
            nc <= k * w + k * (xl + 1) + k * d,
            w <= 2 * a + 2 * pp,
            d == a + xl + 1,
            a + xl + 1 == s + m,
            m <= s + 1,
            k == 1000,
    ;
    assert(2 * k * pp <= 4 * k * qq) by (nonlinear_arith)
        requires
            pp <= qq,
            k == 1000,
    ;
    assert(4 * k * (2 * s + qq) == 8000 * s + 4000 * qq) by (nonlinear_arith)
        requires
            k == 1000,
    ;
    assert(k * (6 * s + 3) == 6000 * s + 3000) by (nonlinear_arith)
        requires
            k == 1000,
    ;
    assert(2 * k * pp == 2000 * pp) by (nonlinear_arith)
        requires
            k == 1000,
    ;
    assert(4 * k * qq == 4000 * qq) by (nonlinear_arith)
        requires
            k == 1000,
    ;
    assert(c0 + ci <= 1772 * s + 1207);
    assert(qq == (if sa {
        (m + 2) * r
    } else {
        0
    }));
}

/// The empty cache.
pub proof fn lemma_cache_empty(tr: &Tree, ca: &Cache, sa: bool, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, fa: Set<Seq<u32>>)
    requires
        ca.ent@.len() == tv.len(),
        ca.recs@.len() == tv.len(),
        ca.reads@.len() == tv.len(),
        forall|c: int| 0 <= c < tv.len() ==> !(#[trigger] ca.ent@[c]).has && ca.reads@[c] == 0,
    ensures
        cache_ok(tr, ca, Seq::empty(), 0, false, sa, tv, nm, fa),
{
    reveal(cache_ok);
}

} // verus!
