# 0005: The entity layer, starting with WFC Entity Declared

- **Status:** Accepted on merge
- **Date:** 2026-11-30
- **Plan step:** Phase 1, steps 3 and 4 (plan §4)

## Context

The constraints of §4.1 on entity references (Entity Declared, Parsed Entity, No Recursion,
In DTD) and of §3.1 and §3.3.2 on attribute values (No < in Attribute Values, No External
Entity References) depend on the document's entity declarations. They are the first
constraints that tie one part of a document (the internal subset) to another (the document
element), and the first that §4.1 makes conditional on the document:

> In a document without any DTD, a document with only an internal DTD subset which contains
> no parameter entity references, or a document with "standalone='yes'", for an entity
> reference that does not occur within the external subset or a parameter entity, the Name
> given in the entity reference MUST match that in an entity declaration that does not
> occur within the external subset or a parameter entity, except that well-formed documents
> need not declare any of the following entities: amp, lt, gt, apos, quot.

v1 never reads an external subset. So a document whose DTD has one (or has parameter entity
references in its internal subset), without `standalone='yes'`, may reference an entity that
is declared where the spec cannot see it. For such a document, §4.1 makes Entity Declared a
validity constraint, not a well-formedness one, and libxml2 and expat both accept
`<!DOCTYPE a SYSTEM "x.dtd"><a>&e;</a>`, leaving `&e;` unexpanded.

## Decision

**1. Where Entity Declared does not apply, an undeclared reference is accepted and stays
unexpanded.** This follows the W3C text and both reference parsers. (The alternative, a
defined out-of-scope rejection, would disagree with both and with the W3C suite.) When the
data model gains entity expansion, an unexpanded reference becomes a node of its own.

**2. The entity rules land in four steps, one PR each:**

1. Entity Declared on the references in the document element, from the names the internal
   subset declares (this record).
2. Parsed Entity, No < in Attribute Values and No External Entity References, which need
   each declaration's kind and literal value.
3. Replacement text, No Recursion and the expansion budget (`ResourceLimit`): plan §4
   step 4 and theorem T4.
4. PE Between Declarations and In DTD.

**3. A reference restricted to declared names is written with the grammar of §3.** The
spec (`spec/src/entities.rs`) restricts [68] `EntityRef` to a set of names `ok`
(`entity_ref_in(ok)`) and rewrites the productions that contain it with that restriction:
[67], [10], [41], [40], [44], [43] and [39] (`element_in(ok)`, by nesting depth as in
decision 0004). Each is the W3C production with one symbol changed, so a reviewer can check
it against the text the same way as the productions themselves.

**4. The declared names come from the internal subset `x`.** `ge_declared_in(x, n)` holds
when `x` is `intSubset GEDecl(n) intSubset`: a [71] `GEDecl` named `n` of its own, not one
inside a comment, a PI, or a parameter entity's replacement text. With the predefined names
this gives `declared_names(x)`.

**5. The document-level predicate says where the constraint applies.**
`wfc_entity_declared` accepts a document when either:

- its prolog is `prolog_exempt()` (an external subset or a parameter entity reference, and
  no `standalone='yes'`) and its element is any [39] `element`; or
- for some internal subset `x`, its prolog is `prolog_declaring(x)` (no DTD; or a DTD with
  internal subset `x` and neither an external subset nor parameter entity references; or
  `standalone='yes'`), and its element is in `element_in(declared_names(x))`.

`spec_entity_declared_result` names `P-1-DOCUMENT` (a new rule ID) or
`WFC-ENTITY-DECLARED`.

**6. What this step does not cover, and how it will be added.** The constraint also applies
to references in attribute-list default values ("The declaration of a general entity MUST
precede any reference to it which appears in a default value in an attribute-list
declaration") and, through §4.4, to the references inside an entity's replacement text.
Those come with steps 2 and 3 as further predicates with the same rule ID, so the predicate
of this step does not change.

## The checker

`interp/entities.rs` checks `element_in(ok)` with the depth table of [39], now generic in
the start-tag, empty-element tag and content-item languages (`tags_items_table` in
`interp/element.rs`). The checkers learn `ok` from a list of names (`names_decide`).

The existential over `x` in `wfc_entity_declared` is decided by trying the empty subset and
every candidate position: right after a `[`, right before a `]`, and an internal subset in
between (`subset_at`). `lemma_subset_position` proves that the subset of any document that
satisfies the constraint is at such a position, so trying them is complete. The empty subset
is tried once, and every other candidate is checked against the prolog before the element
table is built for it (`declares_with`), so a `[]` in content costs one scan, not a table.
In practice there is one real candidate per document.

The names a subset declares are found the same way as the repeated names of Unique Att Spec
(decision 0004): at each top-level position of the subset that starts `<!ENTITY`, the name is
the run of `NameChar`s after the whitespace (`lemma_ge_at_run`), and the matcher checks the
`GEDecl` named that way.

## Verus findings

- Proofs that unfold a nested `cat` grammar several levels deep can blow up on vstd's
  subrange lemmas (`lemma_seq_subrange_len`, `lemma_seq_subrange_index`), each unfolding
  creating fresh subranges. Two fixes worked: walking a string by offsets into one base
  sequence (`lemma_tail`, `lemma_mid`) instead of taking subranges of subranges, and stating
  a lemma over abstract languages (`lemma_kw_name_shape`, `lemma_branch`) so the solver does
  not unfold them. `--profile` with `--verify-only-module` and `--verify-function` shows which
  quantifiers are to blame.
- Large predicates used in loop invariants are cheaper opaque (`#[verifier::opaque]`, with
  `reveal` in small lemmas): `ge_at`, `subset_at`, `declares`.

## Evidence

- 726 verification conditions in total, 102 of them in `interp/entities.rs`, all without
  `rlimit` or `spinoff_prover` attributes. 4 mutations caught: `quot` dropped from the
  predefined names, a declared name never recorded, the exempt case skipped, and `[` looked
  for where the subset's `]` should be.
- `spec/tests/entities.rs`: declared, undeclared and predefined references in content and
  attribute values; nested elements; the exempt cases (external subset, parameter entity
  reference, `standalone='no'`); `standalone='yes'`; declarations that do not count (inside a
  comment or a PI, a parameter entity of the same name, a longer name).
- `oracle/spike/content_diff.py` now decides Entity Declared with the verified checker and
  adds entity references under 15 prologs, with and without internal and external DTDs:
  **0 disagreements** with libxml2 and expat over 46,639 documents. 34 documents that break
  Legal Character in content are set aside, down from 208.
