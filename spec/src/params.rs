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
//! with a space on each side (§4.4.8). The reading fails with `WFC-NO-RECURSION`,
//! `WFC-PE-BETWEEN-DECLARATIONS`, or, in a `standalone='yes'` document, `WFC-ENTITY-DECLARED`
//! for an undeclared reference in the internal subset itself. These are new definitions; the entity definitions of
//! `entities.rs` and `expansion.rs` move to the DTD as read in a later step (decision 0007).
//!
//! Two choices make the reading a function, and the checker proves they lose nothing: a text
//! is split at the shortest item whose remainder is still `wfc_pes_in_internal_subset`
//! (`first_item`), and the replacement text of a binding declaration is chosen (`pe_rt`); in
//! well-formed input both are unique.

#[cfg(verus_only)]
use crate::attlist::p_attlist_decl;
#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::dtd::{
    entity_value_without_pe, markupdecl_without_pe, p_markupdecl, wfc_pes_in_internal_subset,
};
#[cfg(verus_only)]
use crate::entity_decl::{entity_decl_with, p_external_id, p_pe_def};
#[cfg(verus_only)]
use crate::expansion::replacement_text;
#[cfg(verus_only)]
use crate::grammar::*;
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

/// Production [72] `PEDecl` named `n`.
pub open spec fn pe_decl_named(n: Seq<u32>) -> Lang {
    pe_decl_def(n, p_pe_def())
}

/// Any string.
pub open spec fn any_text() -> Lang {
    |t: Seq<u32>| true
}

/// The binding declaration of the parameter entity `n` in the declarations read so far `pre`
/// has its [74] `PEDef` in `def`: XML 1.0 (Fifth Edition) §4.2, the first declaration is
/// binding, and §4.1, a parameter entity is declared before it is referenced. `pre` is a
/// sequence of markup declarations and `S`.
pub open spec fn pe_binds(pre: Seq<u32>, n: Seq<u32>, def: Lang) -> bool {
    p_name_grammar()(n) && cat(
        star(alt(minus(p_markupdecl(), pe_decl_named(n)), p_s())),
        cat(pe_decl_def(n, def), any_text()),
    )(pre)
}

/// The binding declaration of `n` in `pre` is internal, with replacement text `r` (§4.5).
pub open spec fn pe_rt_of(pre: Seq<u32>, n: Seq<u32>, r: Seq<u32>) -> bool {
    pe_binds(pre, n, |v: Seq<u32>| replacement_text(v, r))
}

/// The replacement text of `n` in `pre`, when its binding declaration is internal.
pub open spec fn pe_rt(pre: Seq<u32>, n: Seq<u32>) -> Seq<u32> {
    choose|r: Seq<u32>| pe_rt_of(pre, n, r)
}

// --- The items of a text ----------------------------------------------------------------------

/// One item of `wfc_pes_in_internal_subset`: a markup declaration without parameter-entity
/// references inside it, an `S`, or a [69] `PEReference` between declarations (§2.8).
pub open spec fn item() -> Lang {
    alt(markupdecl_without_pe(), alt(p_s(), p_pe_reference()))
}

/// `t[0..i]` is an item and the rest of `t` is still `wfc_pes_in_internal_subset`.
pub open spec fn item_split(t: Seq<u32>, i: int) -> bool {
    1 <= i <= t.len() && item()(t.subrange(0, i)) && wfc_pes_in_internal_subset()(t.subrange(i, t.len() as int))
}

/// The length of the first item of `t`: the shortest split (see the module comment).
pub open spec fn first_item(t: Seq<u32>) -> int {
    choose|i: int| item_split(t, i) && forall|j: int| 1 <= j < i ==> !#[trigger] item_split(t, j)
}

/// An entity or attribute-list declaration: what §5.1 stops processing after an unread
/// reference.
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

/// One item `it`, read with fuel `f` in the state `(pre, cut, stack)`, in a document whose
/// `standalone` is `sa` (decision 0007, follow-up).
pub open spec fn read_item(f: nat, sa: bool, pre: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>) -> Read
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
                Read::Fail(Rule::WfcPeBetweenDeclarations)
            } else {
                match read_text((f - 1) as nat, sa, pre + str(" "), cut, stack.push(n), r) {
                    Read::Ok(o, c) => Read::Ok(str(" ") + o + str(" "), c),
                    other => other,
                }
            }
        } else if sa && stack.len() == 0 && !pe_binds(pre, n, p_pe_def()) {
            // WFC Entity Declared (§4.1): in a `standalone='yes'` document, a reference in the
            // internal subset itself (not inside a parameter entity) to a parameter entity
            // not declared before it.
            Read::Fail(Rule::WfcEntityDeclared)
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

/// A text `t` in `wfc_pes_in_internal_subset`, read item by item from the state
/// `(pre, cut, stack)`: each item in the state the previous one leaves; the first failure is
/// the text's. A text outside that grammar reads as nothing: an included replacement text is
/// checked before it is read (`read_item`), and the internal subset itself is checked by WFC
/// PEs in Internal Subset (`dtd.rs`).
pub open spec fn read_text(f: nat, sa: bool, pre: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>) -> Read
    decreases f, t.len(), 1nat,
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        Read::Ok(Seq::empty(), cut)
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            Read::Ok(Seq::empty(), cut)
        } else {
            match read_item(f, sa, pre, cut, stack, t.subrange(0, i)) {
                Read::Ok(o1, c1) => match read_text(f, sa, pre + o1, c1, stack, t.subrange(i, t.len() as int)) {
                    Read::Ok(o2, c2) => Read::Ok(o1 + o2, c2),
                    other => other,
                },
                other => other,
            }
        }
    }
}

/// The internal subset `x` read with fuel `f`.
pub open spec fn dtd_read_at(f: nat, sa: bool, x: Seq<u32>) -> Read {
    read_text(f, sa, Seq::empty(), false, Seq::empty(), x)
}

/// The internal subset `x` as read: the outcome at the least fuel that is not exhausted
/// (decision 0007: a fuel above the number of parameter-entity declarations read never is).
pub open spec fn dtd_read(sa: bool, x: Seq<u32>) -> Read {
    if exists|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) {
        let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
        dtd_read_at(f, sa, x)
    } else {
        Read::Fuel
    }
}

} // verus!
