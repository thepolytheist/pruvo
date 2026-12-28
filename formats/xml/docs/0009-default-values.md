# 0009: Entity references in attribute-list default values

- **Status:** Accepted, with decision 5 (#53); implemented (#54, #55, #56 and PR 4, follow-ups below)
- **Date:** 2026-12-03
- **Plan step:** Phase 1, step 4 (plan §4); the part of [decision 0005](0005-entity-declared.md)
  §6 still open: references in attribute-list default values

## Context

A [52] `AttlistDecl` can give an attribute a default value, the [10] `AttValue` of a [60]
`DefaultDecl`. Its entity references fall under the same constraints as references in an
attribute value of the document:

- **§3.3.2, production [60]:** carries WFC No < in Attribute Values and WFC No External Entity
  References.
- **§4.1 WFC Entity Declared:** "The declaration of a general entity MUST precede any reference
  to it which appears in a default value in an attribute-list declaration."
- **§4.1:** WFC Parsed Entity and WFC No Recursion apply to every entity reference.
- **§4.1:** WFC Legal Character applies to every character reference.

The spec checks all of these only for the references the document element reaches, directly or
through replacement texts (decisions 0005 and 0006). A reference in a default value is
checked by none of them, so the spec accepts documents that both reference parsers reject. In
`formats/xml/docs/traceability.md` the rows for [60] and for Entity Declared in default values say "not
yet".

## What the reference parsers do (libxml2 2.15.4, expat 2.11.0)

Probed in the pinned images; "reject" means a non-zero exit status (ledgers 0001, 0002).

| Internal subset, element `<d/>` | libxml2 | expat |
|---|---|---|
| `<!ENTITY e '&#60;'><!ATTLIST d a CDATA '&e;'>` | reject (`'<' in entity 'e'`) | reject |
| the same for an element type the document never uses (`<!ATTLIST x ...>`) | reject | reject |
| the same with `#FIXED`, or as a second attribute of the declaration | reject | reject |
| `<!ENTITY f '&#60;'><!ENTITY e '&f;'><!ATTLIST d a CDATA '&e;'>` (indirect) | reject | reject |
| `<!ENTITY e SYSTEM 'x'><!ATTLIST d a CDATA '&e;'>` | reject (external) | reject |
| an unparsed `e` | reject | reject |
| `<!ENTITY e '&e;'><!ATTLIST d a CDATA '&e;'>` | reject (loop) | reject |
| `<!ENTITY e '&#38;#0;'>`, or `'a&#38;b'`, referenced in a default | reject | reject |
| `<!ATTLIST d a CDATA '&e;'><!ENTITY e 'x'>` (declared after) | reject (`not defined`) | reject |
| `<!ENTITY e '&f;'><!ATTLIST d a CDATA '&e;'><!ENTITY f 'x'>` (`f` after) | reject | reject |
| `<!ATTLIST d a CDATA '&u;'>` (never declared) | reject | reject |
| the same with an external subset, or after `%p;` | accept (warning) | accept |
| the same with `standalone='yes'` and an external subset | reject | reject |
| `SYSTEM 'x'` and `<!ATTLIST d a CDATA '&e;'><!ENTITY e '&#60;'>` | accept (`e` not defined yet) | accept |
| `<!ENTITY e 'x'><!ATTLIST d a CDATA '&e;'><!ENTITY e '&#60;'>` (first binds) | accept | accept |
| `%u;<!ENTITY e '&#60;'><!ATTLIST d a CDATA '&e;'>` (§5.1 cutoff) | reject | accept |
| `<!ATTLIST d a CDATA '&#0;'>` (illegal character reference in the default itself) | reject | reject |
| `<!ATTLIST d a CDATA '&#60;'>`, `'&lt;'`, or `'&e;'` with `e` = `x` | accept | accept |

Both parsers check every default value they process, whether or not an element uses it.
Each reference binds among the declarations read before the attribute-list declaration. A
declaration after the §5.1 cutoff is not processed; libxml2 processes it anyway (ledger 0017).

## Decision (proposed)

**1. Default values are roots.** Each default value of an `AttlistDecl` in the DTD as read
(`dtd_text`, decisions 0007 and 0008) is a root. Its references are references in an attribute
value (`a = true`). Declarations the §5.1 cutoff removes are not in the DTD as read, so their
defaults are not roots. Defaults count whether or not the document uses their element type,
as both parsers do: the constraints are on the declaration ([60]), not on its use.

**2. A default binds where it is declared.** The references of a default value, and those
reached from them through replacement texts, bind among the declarations of the DTD as read
*before* the `AttlistDecl` (its prefix `y`, ending at an item boundary). That is the reference
graph of `y`, not of the whole DTD (§4.1: "MUST precede"). For the document element nothing
changes: its references bind over the whole DTD as read.

**3. The constraints.** `reachable(s, x, a, n)` gains the default roots: `(a, n)` is a reference
in a default value whose prefix is `x`, or reached from one in the graph of `x`. Every
constraint stated over `reachable` then covers default values with no change of its own:

- No Recursion;
- `AttValue` text of a replacement text (P-10-ATTVALUE);
- No < in Attribute Values (direct and indirect);
- Parsed Entity;
- No External Entity References.

Legal Character in entity values already checks every entity value (ledgers 0010, 0011). A
character reference written in a default value itself is not checked today: the spec accepts
`<!ATTLIST d a CDATA '&#0;'>`, which both parsers reject. Legal Character
(`entities_legal_characters`) gains the default values of the DTD as read, as ledger 0011 did
for entity values: every default value, whatever references it.

**4. Entity Declared.** Where it applies (`prolog_declaring`), a reference in a default value
of the internal subset itself must be declared before the `AttlistDecl`, outside parameter
entities. So `reachable_declaring` gains roots at the raw subset's own `AttlistDecl`s, with
the raw prefix `y0` and `declared_names(y0)` (§4.1; as ledger 0015 does for the whole subset).
A default value inside a parameter entity's replacement text is exempt: its reference "occurs
within a parameter entity".

**5. The budget (for review).** A default value is expanded when its declaration is processed.
The proposal counts each default value's expansion in `doc_measures`, like a root of the
document element: one budget for the document (decision 0007, decision 2), with no unbounded
expansion hiding in a declaration. T4a's statement does not change. Part 1 then bounds every
measure including the defaults'; the length bound on `doc_expansion` (the element's text) is
unaffected. The alternative is to leave defaults out of the budget: a smaller change, but then
a DTD can hide a billion laughs in a default value of an unused element type, and the budget
no longer bounds what a processor expands.

**Rule IDs.** No new ones: each failure names the rule it breaks, as for the element.

## The PRs

1. This record, for review.
2. New items: the traced grammar of `AttlistDecl` that collects its defaults' references
   (`attlist_default_refs`), and the default roots of a DTD as read with their prefixes
   (`default_roots`), with checkers and proofs.
3. A spec change with its ledger entry: `reachable` and `reachable_declaring` with the default
   roots, and (if 5 is accepted) `doc_measures`. The checkers (`interp::refgraph` roots per
   prefix) and T4a's proof follow.
4. Tests and a harness run (`formats/xml/oracle/spike/` against libxml2 and expat). The traceability rows
   for [60] and for Entity Declared in default values get filled in.

## Follow-up: the references and the characters of default values (PR 2a)

PR 2 is split in two. This part adds new items only; no existing definition changes.

- **Spec (`expansion.rs`):**
  - `attlist_decl_t`, `att_def_t` and `default_decl_t` transcribe [52], [53] and [60] as traced
    grammars. `attlist_default_refs()` collects the references of a declaration's default
    values, each in an attribute value (`a = true`).
  - `att_value_legal`, `default_decl_legal`, `att_def_legal` and `attlist_decl_legal` are [10],
    [60], [53] and [52] with every character reference in a default value naming a [2] `Char`
    (decision 3). PR 3 puts `attlist_decl_legal` into `markupdecl_legal_chars`.
- **Checkers and proofs:**
  - `interp::refscan::lemma_attlist_default_refs_scan`: the references are those of the
    reference scanner started in a tag; `attlist_default_refs_of` returns them.
  - `interp::expansion::is_attlist_decl_legal`, by the generic matcher.
  - `interp::dtd::markupdecl_gen_a` and `int_subset_gen_a` take the `AttlistDecl` as a third
    parameter; `markupdecl_gen` and `int_subset_gen` are these with [52].
    `interp::expansion::is_int_subset_legal_chars_a` checks a subset with both entity values
    and default values legal.

## Follow-up: the default values of the DTD as read (PR 2b)

New items only, in `params.rs`:

- `roots_item` and `roots_text` mirror `read_item` and `read_text`. They list each `AttlistDecl`
  read as a `DefaultRoot` `(pre, own, top, decl)`:
  - `pre` is the DTD as read before it: its binding prefix (decision 2).
  - `own` holds the internal subset's own declarations before it (decision 4).
  - `top` says whether it is in the internal subset itself rather than in a parameter entity.
  - `decl` is the declaration.

  A declaration the §5.1 cutoff skips is not listed, and the declarations in an included
  parameter entity are listed in reading order.
- `dtd_roots(sa, x)` takes them at the fuel `dtd_read` takes. A reading that fails has none: its
  document is not well-formed whatever its default values, and `dtd_roots_x` then returns none.

Where Entity Declared applies (`prolog_declaring`), the subset has no parameter-entity reference
or is standalone. Either way nothing is cut, so the roots with `top` are every `AttlistDecl`
of the subset itself. PR 3 uses them.

In `interp::params`:

- `dtd_roots_x` reads like `dtd_read_x` and records each root as two lengths:
  - the length of the output before it;
  - the length of the subset's own declarations before it (returned as the third result).

  So it copies no prefix (`roots_ok`).
- `lemma_mono_roots_text` and `lemma_dtd_roots_at` relate the fuel it uses (`x.len()`) to the
  least fuel.

## Follow-up: default values as roots of the constraints (PR 3a, ledger 0021)

PR 3 is split in two: 3a for the constraints, 3b for the budget (decision 5).

- **Spec (`expansion.rs`):**
  - `reachable` gains `default_reachable` (decisions 1 to 3).
  - `reachable_declaring` gains `default_reachable_declaring` (decision 4).
  - `markupdecl_legal_chars` takes `attlist_decl_legal` (decision 3).
- **Checker (`interp::entities`):**
  - `x_ok` for the reference constraints is `x_refs_ok && x_dflt_ok`. `x_dflt_ok` states each
    constraint at the default roots of one candidate subset.
  - `dflt_first_broken` reads the roots once per subset (`dtd_roots_x`). For each split and
    root, `root_first_broken` builds the reference graph of the root's prefix, and for Entity
    Declared that of the subset's own declarations before it.
  - A root whose default values hold no reference is skipped, and the search stops once no
    earlier constraint can be found.
  - The tables are rebuilt for each root with references, from that root's prefix. That is at
    least quadratic in the number of such declarations, and the table building itself can
    add a further factor. Sharing the bindings across roots (each still limited to its own
    prefix, so that a later declaration never serves an earlier default) is left for later.
- **T4a:** `lemma_reach_child` covers the new disjunct (`lemma_default_reach_child`).

PR 3b adds the default values' expansions to `doc_measures`.

## Follow-up: the default values in the budget (PR 3b, ledger 0022)

- **Spec (`expansion.rs`):** `root_measure` and `dflt_measures` (new) give the measures of the
  default values. `doc_measures` combines them with the DTD's and the element's (decision 5).
- **Checker:**
  - `interp::measure::split_summary` returns the capped summary of a set of roots.
    `lemma_comb_summ` combines two summaries, and `lemma_summ_over` decides a limit from one.
  - `interp::entities::x_limits` joins the capped summaries of the reading, of each default
    root (`dflt_summary`) and of the element. It decides each limit from the result.
  - This replaces subtracting the reading's measure from the budget (`bsub`).
- **T4a:** the statement is unchanged.
  - Part 1's length bound needs a measure of the default values (`lemma_dflt_measures_exist`).
  - Each reference in a default value expands, by No Recursion over `reachable` (PR 3a),
    through `lemma_reachable_good`. That lemma already held for any prefix.

## Follow-up: the harness (PR 4)

`formats/xml/oracle/spike/default_diff.py` builds 4,032 documents. Each combines:
- a declaration of `e` (once, or twice in either order, for the first binding declaration)
  and one of `f` (the rows of the table above);
- an `AttlistDecl` whose defaults reference `e` or `u`, or hold a character reference;
- an order: the declarations before it, after it, after `%u;`, or with the `AttlistDecl`
  read from a parameter entity;
- `standalone='yes'` or not, and an external subset or not.

The script compares the verified verdict (`formats/xml/oracle/examples/pe_check.rs`) with libxml2 and
expat. Documents with `SYSTEM` are compared with libxml2 only, as in `pe_diff.py`. 310
disagree, in three shapes:

- **176, after `%u;`:** libxml2 processes the declarations after the cutoff, so it rejects a
  default value the spec and expat do not process (ledger 0017).
- **30, after `%u;`:** expat does not check the declarations after the cutoff at all, so it
  accepts `&#0;` in a default value there. It also accepts a `<` or a bare `&` in one. The
  spec and libxml2 reject (ledger 0023, IMPL-BUG:expat).
- **104, read from a parameter entity, with `standalone='yes'`:** libxml2 applies Entity
  Declared to an undeclared reference in a default value read from a parameter entity. The
  spec, as decision 4 says, and expat treat the reference as occurring within the parameter
  entity (ledger 0024, STD-AMBIGUITY).

Every other document gets the same verdict from all three.
