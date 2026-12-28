//! XML 1.0 (Fifth Edition) §2.8, §4.1, §4.4.8 and §5.1: internal parameter entities read in
//! the internal subset, WFC PE Between Declarations, and No Recursion for parameter entities
//! (decision 0007 and its follow-up on the stateful reading).
//!
//! The internal subset is read left to right as a sequence of items: markup declarations
//! without parameter-entity references inside them, `S`, and [69] `PEReference`s between
//! declarations, the items of `wfc_pes_in_internal_subset`. Reading carries a state: the
//! declarations read so far (`pre`), the §5.1 cutoff flag (`cut`), and the stack of parameter
//! entities being included (`stack`). A reference to a parameter entity whose binding
//! declaration in `pre` is internal is replaced by its replacement text, read the same way,
//! with a space on each side (§4.4.8). The reading fails with `WFC-NO-RECURSION` or
//! `WFC-PE-BETWEEN-DECLARATIONS`. A reference to a parameter entity that is not declared is not
//! read; it is no failure, since production [69] carries Entity Declared only as a validity
//! constraint (§4.1, ledger 0063). These are new definitions; the entity definitions of
//! `entities.rs` and `expansion.rs` move to the DTD as read in a later step (decision 0007).
//!
//! Two choices make the reading a function, and the checker proves they lose nothing: a text
//! is split at the shortest item whose remainder is still `wfc_pes_in_internal_subset`
//! (`first_item`), and the binding declaration of a parameter entity is the one at the least
//! position (`pe_first`, ledger 0014), whose replacement text is unique (`pe_rt`).

#[cfg(verus_only)]
use crate::attlist::p_attlist_decl;
#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::dtd::{
    entity_value_without_pe, markupdecl_without_pe, p_int_subset, p_markupdecl,
    wfc_pes_in_internal_subset,
};
#[cfg(verus_only)]
use crate::entities::xml_decl_standalone;
#[cfg(verus_only)]
use crate::entity_decl::{entity_decl_with, p_external_id, p_pe_def};
#[cfg(verus_only)]
use crate::expansion::replacement_text;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::model::Limit;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::references::p_pe_reference;
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

// --- Parameter-entity declarations ------------------------------------------------------------

/// Production [74] `PEDef`, XML 1.0 (Fifth Edition) §4.2, restricted to `def`.
pub open spec fn pe_def_and(def: Lang) -> Lang {
    |t: Seq<u32>| p_pe_def()(t) && def(t)
}

/// Production [72] `PEDecl`, XML 1.0 (Fifth Edition) §4.2, with its `Name` fixed to `n` and its
/// [74] `PEDef` in `def`.
pub open spec fn pe_decl_def(n: Seq<u32>, def: Lang) -> Lang {
    cat(
        lit(str("<!ENTITY")),
        cat(
            p_s(),
            cat(
                lit(str("%")),
                cat(p_s(), cat(lit(n), cat(p_s(), cat(pe_def_and(def), cat(opt(p_s()), lit(str(">"))))))),
            ),
        ),
    )
}

/// Any string (the rest of the declarations after a binding one, §4.2).
pub open spec fn any_text() -> Lang {
    |t: Seq<u32>| true
}

/// A [72] `PEDecl` named `n`, with its [74] `PEDef` in `def`, starts at position `i` of the
/// declarations read so far `pre`: XML 1.0 (Fifth Edition) §4.2. Before `i`, `pre` is whole
/// [29] `markupdecl`s and [3] `S`.
pub open spec fn pe_decl_at(pre: Seq<u32>, n: Seq<u32>, i: int, def: Lang) -> bool {
    &&& 0 <= i <= pre.len()
    &&& p_name_grammar()(n)
    &&& star(alt(p_markupdecl(), p_s()))(pre.subrange(0, i))
    &&& cat(pe_decl_def(n, def), any_text())(pre.subrange(i, pre.len() as int))
}

/// The position of the binding declaration of the parameter entity `n` in `pre`: XML 1.0
/// (Fifth Edition) §4.2, "the first declaration encountered is binding", the least position
/// where a [72] `PEDecl` named `n` starts (ledger 0014).
pub open spec fn pe_first(pre: Seq<u32>, n: Seq<u32>) -> int {
    choose|i: int| pe_decl_at(pre, n, i, p_pe_def()) && forall|j: int| 0 <= j < i ==> !#[trigger] pe_decl_at(pre, n, j, p_pe_def())
}

/// The binding declaration of the parameter entity `n` in the declarations read so far `pre`
/// has its [74] `PEDef` in `def`: XML 1.0 (Fifth Edition) §4.2, productions [72] `PEDecl` and
/// [74] `PEDef`, the first declaration (`pe_first`), and §4.1, a parameter entity is declared
/// before it is referenced. `pre` is a sequence of [29] `markupdecl`s and [3] `S`.
pub open spec fn pe_binds(pre: Seq<u32>, n: Seq<u32>, def: Lang) -> bool {
    (exists|i: int| #[trigger] pe_decl_at(pre, n, i, p_pe_def())) && pe_decl_at(pre, n, pe_first(pre, n), def)
}

/// The binding declaration of `n` in `pre` is internal ([9] `EntityValue` in [74] `PEDef`), with
/// replacement text `r`: XML 1.0 (Fifth Edition) §4.2 and §4.5.
pub open spec fn pe_rt_of(pre: Seq<u32>, n: Seq<u32>, r: Seq<u32>) -> bool {
    pe_binds(pre, n, |v: Seq<u32>| replacement_text(v, r))
}

/// The replacement text of `n` in `pre`, when its binding declaration is internal: XML 1.0
/// (Fifth Edition) §4.5. The binding declaration is at one position (`pe_first`), and the
/// replacement text of the entity value there is unique; `choose` names it.
pub open spec fn pe_rt(pre: Seq<u32>, n: Seq<u32>) -> Seq<u32> {
    choose|r: Seq<u32>| pe_rt_of(pre, n, r)
}

// --- The items of a text ----------------------------------------------------------------------

/// One item of `wfc_pes_in_internal_subset`, XML 1.0 (Fifth Edition) §2.8, productions [28b]
/// `intSubset` and [28a] `DeclSep`: a [29] `markupdecl` without parameter-entity references
/// inside it (WFC PEs in Internal Subset), an [3] `S`, or a [69] `PEReference`.
pub open spec fn item() -> Lang {
    alt(markupdecl_without_pe(), alt(p_s(), p_pe_reference()))
}

/// `t[0..i]` is an item of [28b] `intSubset` (§2.8) and the rest of `t` is still
/// `wfc_pes_in_internal_subset`.
pub open spec fn item_split(t: Seq<u32>, i: int) -> bool {
    1 <= i <= t.len() && item()(t.subrange(0, i)) && wfc_pes_in_internal_subset()(t.subrange(i, t.len() as int))
}

/// The length of the first item of `t` as [28b] `intSubset` (§2.8): the shortest split (see the
/// module comment).
pub open spec fn first_item(t: Seq<u32>) -> int {
    choose|i: int| item_split(t, i) && forall|j: int| 1 <= j < i ==> !#[trigger] item_split(t, j)
}

/// An entity or attribute-list declaration, XML 1.0 (Fifth Edition) productions [70]
/// `EntityDecl` and [52] `AttlistDecl`: what §5.1 stops processing after an unread reference.
pub open spec fn entity_or_attlist_decl() -> Lang {
    alt(entity_decl_with(entity_value_without_pe()), p_attlist_decl())
}

// --- The reading --------------------------------------------------------------------------------

/// The outcome of reading a text: what it emits and the cutoff flag it ends with, a failure
/// naming its rule, or fuel exhausted (nesting deeper than the fuel).
pub enum Read {
    Ok(Seq<u32>, bool),
    Fail(Rule),
    Fuel,
}

/// The constraint of XML 1.0 (Fifth Edition) §2.8 that an included replacement text `r` breaks when
/// it is not `wfc_pes_in_internal_subset`: WFC PEs in Internal Subset if it is declarations ([28b]
/// `intSubset`), so that only a parameter-entity reference within one of them is at fault, as
/// `dtd::spec_int_subset_result` reports it for the internal subset itself; else WFC PE Between
/// Declarations (ledger 0066).
pub open spec fn pe_text_rule(r: Seq<u32>) -> Rule {
    if p_int_subset()(r) {
        Rule::WfcPEsInInternalSubset
    } else {
        Rule::WfcPeBetweenDeclarations
    }
}

/// One item `it` of [28b] `intSubset`, read with fuel `f` in the state `(pre, own, cut,
/// stack)`, in a document whose `standalone` is `sa` (decision 0007, follow-up). `own` holds the
/// declarations of the internal subset itself read so far, not those from parameter entities; it
/// does not affect what is read, and is the state `roots_item` records.
///
/// - §4.4.8, Included as PE: a reference whose binding declaration (§4.2) is internal is
///   replaced by its replacement text (§4.5), read the same way, with a space on each side;
///   WFC No Recursion (§4.1) if the entity is already being included, and if its replacement text
///   is not `wfc_pes_in_internal_subset`, the constraint of §2.8 that `pe_text_rule` names.
/// - §5.1: any other reference is not read, one to an undeclared parameter entity included
///   (Entity Declared is only a validity constraint on [69] `PEReference`, §4.1, ledger 0063);
///   without `standalone='yes'`, the entity and attribute-list declarations after it are not
///   processed.
pub open spec fn read_item(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    it: Seq<u32>,
) -> Read
    decreases f, it.len(), 0nat,
{
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f == 0 {
                Read::Fuel
            } else if stack.contains(n) {
                Read::Fail(Rule::WfcNoRecursion)
            } else if !wfc_pes_in_internal_subset()(r) {
                Read::Fail(pe_text_rule(r))
            } else {
                match read_text((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), r) {
                    Read::Ok(o, c) => Read::Ok(str(" ") + o + str(" "), c),
                    other => other,
                }
            }
        } else {
            // Not read: external, or not declared before this point (§5.1). Without
            // `standalone='yes'`, the entity and attribute-list declarations after it are not
            // processed.
            Read::Ok(Seq::empty(), cut || !sa)
        }
    } else if cut && entity_or_attlist_decl()(it) {
        Read::Ok(Seq::empty(), cut)
    } else {
        Read::Ok(it, cut)
    }
}

/// A text `t` in `wfc_pes_in_internal_subset` (XML 1.0 (Fifth Edition) §2.8, [28b]
/// `intSubset`), read item by item from the state `(pre, own, cut, stack)`: each item in the
/// state the previous one leaves; the first failure is the text's. At the top level (empty
/// stack) each item that is not a reference is also one of the internal subset's own. A text outside that grammar reads as nothing: an included replacement text is
/// checked before it is read (`read_item`), and the internal subset itself is checked by WFC
/// PEs in Internal Subset (`dtd.rs`).
pub open spec fn read_text(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    t: Seq<u32>,
) -> Read
    decreases f, t.len(), 1nat,
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        Read::Ok(Seq::empty(), cut)
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            Read::Ok(Seq::empty(), cut)
        } else {
            let it = t.subrange(0, i);
            let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                own + it
            } else {
                own
            };
            match read_item(f, sa, pre, own, cut, stack, it) {
                Read::Ok(o1, c1) => match read_text(f, sa, pre + o1, own2, c1, stack, t.subrange(i, t.len() as int)) {
                    Read::Ok(o2, c2) => Read::Ok(o1 + o2, c2),
                    other => other,
                },
                other => other,
            }
        }
    }
}

/// The internal subset `x`, XML 1.0 (Fifth Edition) §2.8 [28b] `intSubset`, read with fuel `f`.
pub open spec fn dtd_read_at(f: nat, sa: bool, x: Seq<u32>) -> Read {
    read_text(f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x)
}

/// The internal subset `x` as read (XML 1.0 (Fifth Edition) §2.8, §4.4.8, §5.1): the outcome at
/// the least fuel that is not exhausted (decision 0007: a fuel above the number of
/// parameter-entity declarations read never is).
pub open spec fn dtd_read(sa: bool, x: Seq<u32>) -> Read {
    if exists|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) {
        let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
        dtd_read_at(f, sa, x)
    } else {
        Read::Fuel
    }
}

// --- The default values of the DTD as read (decision 0009) ---------------------------------

/// A [52] `AttlistDecl` of the DTD as read, XML 1.0 (Fifth Edition) §3.3 (decision 0009):
/// `(pre, own, top, decl)`, where `pre` is the DTD as read before it, `own` holds the internal
/// subset's own declarations read before it, `top` says whether it is in the internal subset
/// itself (not in a parameter entity), and `decl` is the declaration.
pub type DefaultRoot = (Seq<u32>, Seq<u32>, bool, Seq<u32>);

/// The `AttlistDecl`s read from the item `it`, in the reading of `read_item` (decision 0009): the
/// item itself when it is one that is processed (§5.1), or those of the replacement text a
/// [69] `PEReference` includes (§4.4.8).
pub open spec fn roots_item(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    it: Seq<u32>,
) -> Seq<DefaultRoot>
    decreases f, it.len(), 0nat,
{
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f == 0 || stack.contains(n) || !wfc_pes_in_internal_subset()(r) {
                Seq::empty()
            } else {
                roots_text((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(n), r)
            }
        } else {
            Seq::empty()
        }
    } else if cut && entity_or_attlist_decl()(it) {
        Seq::empty()
    } else if p_attlist_decl()(it) {
        seq![(pre, own, stack.len() == 0, it)]
    } else {
        Seq::empty()
    }
}

/// The `AttlistDecl`s read from the text `t`, item by item in the reading of `read_text`
/// (decision 0009).
pub open spec fn roots_text(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    t: Seq<u32>,
) -> Seq<DefaultRoot>
    decreases f, t.len(), 1nat,
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        Seq::empty()
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            Seq::empty()
        } else {
            let it = t.subrange(0, i);
            let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                own + it
            } else {
                own
            };
            let r1 = roots_item(f, sa, pre, own, cut, stack, it);
            match read_item(f, sa, pre, own, cut, stack, it) {
                Read::Ok(o1, c1) => r1 + roots_text(f, sa, pre + o1, own2, c1, stack, t.subrange(i, t.len() as int)),
                _ => r1,
            }
        }
    }
}

/// The `AttlistDecl`s of the internal subset `x` as read (`dtd_read`), with the DTD as read
/// before each (decision 0009): at the fuel `dtd_read` takes. A reading that fails has none: its
/// document is not well-formed (§4.1, §2.8), whatever its default values.
pub open spec fn dtd_roots(sa: bool, x: Seq<u32>) -> Seq<DefaultRoot> {
    if dtd_read(sa, x) is Ok {
        let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
        roots_text(f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x)
    } else {
        Seq::empty()
    }
}

// --- The budgeted reading (decision 0008) -----------------------------------------------------

/// The outcome of reading with a budget: as `Read`, with the measure `(depth, count, size)` so
/// far on success, or the first limit the measure exceeds (decision 0008).
pub enum ReadB {
    Ok(Seq<u32>, bool, (nat, nat, nat)),
    Fail(Rule),
    Limit(Limit),
    Fuel,
}

/// The measure `u` with one more inclusion, at depth `d`, of a replacement text `r`: one
/// expansion, as deep as the deeper of the two, and `r` copied (decision 0008; the two spaces of
/// XML 1.0 (Fifth Edition) §4.4.8 are not counted).
pub open spec fn measure_inc(u: (nat, nat, nat), d: nat, r: Seq<u32>) -> (nat, nat, nat) {
    (if u.0 < d { d } else { u.0 }, u.1 + 1, u.2 + r.len())
}

/// The first limit of `lim = (depth, count, size)` that the measure `u` exceeds, in the order
/// depth, count, size (as `expansion::spec_expansion_result` orders them): the budget on the
/// inclusions of XML 1.0 (Fifth Edition) §4.4.8 (decision 0008).
pub open spec fn first_over(u: (nat, nat, nat), lim: (nat, nat, nat)) -> Option<Limit> {
    if u.0 > lim.0 {
        Some(Limit::EntityExpansionDepth)
    } else if u.1 > lim.1 {
        Some(Limit::EntityExpansionCount)
    } else if u.2 > lim.2 {
        Some(Limit::EntityExpansionSize)
    } else {
        None
    }
}

/// `read_item` with the budget `lim` and the measure `u` so far (decision 0008): one item of
/// XML 1.0 (Fifth Edition) §2.8 [28b] `intSubset`, a [28a] `DeclSep` [69] `PEReference` (§4.1)
/// included as in §4.4.8 or not read as in §5.1, or a declaration. A reference
/// that is read makes the checks of `read_item` first, then counts as one inclusion at depth
/// one more than the stack (`measure_inc`); if the measure then exceeds `lim`, the reading stops
/// with that limit (`first_over`).
pub open spec fn read_item_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
) -> ReadB
    decreases f, it.len(), 0nat,
{
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f == 0 {
                ReadB::Fuel
            } else if stack.contains(n) {
                ReadB::Fail(Rule::WfcNoRecursion)
            } else if !wfc_pes_in_internal_subset()(r) {
                ReadB::Fail(pe_text_rule(r))
            } else {
                let u1 = measure_inc(u, stack.len() + 1, r);
                match first_over(u1, lim) {
                    Some(l) => ReadB::Limit(l),
                    None => match read_text_b((f - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(n), u1, r) {
                        ReadB::Ok(o, c, u2) => ReadB::Ok(str(" ") + o + str(" "), c, u2),
                        other => other,
                    },
                }
            }
        } else {
            ReadB::Ok(Seq::empty(), cut || !sa, u)
        }
    } else if cut && entity_or_attlist_decl()(it) {
        ReadB::Ok(Seq::empty(), cut, u)
    } else {
        ReadB::Ok(it, cut, u)
    }
}

/// `read_text` with the budget `lim` and the measure `u` so far (decision 0008): a text of
/// XML 1.0 (Fifth Edition) §2.8 [28b] `intSubset`, read item by item.
pub open spec fn read_text_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
) -> ReadB
    decreases f, t.len(), 1nat,
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        ReadB::Ok(Seq::empty(), cut, u)
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            ReadB::Ok(Seq::empty(), cut, u)
        } else {
            let it = t.subrange(0, i);
            let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                own + it
            } else {
                own
            };
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => match read_text_b(f, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int)) {
                    ReadB::Ok(o2, c2, u2) => ReadB::Ok(o1 + o2, c2, u2),
                    other => other,
                },
                other => other,
            }
        }
    }
}

/// The internal subset `x`, XML 1.0 (Fifth Edition) §2.8 [28b] `intSubset`, read as in §4.4.8
/// and §5.1 with the budget `lim = (depth, count, size)` (decision 0008):
/// the first event of the reading in document order, a failure or a limit exceeded, or the DTD
/// as read with its measure. The fuel is one more than the depth limit, which no reading within
/// it exhausts (`interp::params::lemma_dtd_read_b`).
pub open spec fn dtd_read_b(sa: bool, lim: (nat, nat, nat), x: Seq<u32>) -> ReadB {
    read_text_b(lim.0 + 1, sa, lim, Seq::empty(), Seq::empty(), false, Seq::empty(), (0nat, 0nat, 0nat), x)
}

// --- The DTD as read for a document ------------------------------------------------------------

/// The document `s` starts with an [23] `XMLDecl` whose [32] `SDDecl` is `'yes'`: XML 1.0 (Fifth
/// Edition) §2.9, the standalone flag of the §5.1 cutoff.
pub open spec fn doc_standalone(s: Seq<u32>) -> bool {
    exists|i: int| 0 <= i <= s.len() && #[trigger] xml_decl_standalone()(s.subrange(0, i))
}

/// The DTD as read from the internal subset `x` of the document `s`: what `dtd_read` emits, or
/// nothing when the reading fails (the document is then not well-formed, `dtd_fails`; decision
/// 0007, ledger 0015). An internal subset that breaks WFC PEs in Internal Subset is not read
/// (`read_text`); it stands for itself, so its declarations still bind (that WFC is checked on
/// its own, `dtd::wfc_pes_in_internal_subset`).
pub open spec fn dtd_text(s: Seq<u32>, x: Seq<u32>) -> Seq<u32> {
    if !wfc_pes_in_internal_subset()(x) {
        x
    } else {
        match dtd_read(doc_standalone(s), x) {
            Read::Ok(o, _) => o,
            _ => Seq::empty(),
        }
    }
}

} // verus!
