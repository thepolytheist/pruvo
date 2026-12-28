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
spec (`formats/xml/spec/src/entities.rs`) restricts [68] `EntityRef` to a set of names `ok`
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
of this step does not change. (Default values: [decision 0009](0009-default-values.md).)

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
- `formats/xml/spec/tests/entities.rs`: declared, undeclared and predefined references in content and
  attribute values; nested elements; the exempt cases (external subset, parameter entity
  reference, `standalone='no'`); `standalone='yes'`; declarations that do not count (inside a
  comment or a PI, a parameter entity of the same name, a longer name).
- `formats/xml/oracle/spike/content_diff.py` now decides Entity Declared with the verified checker and
  adds entity references under 15 prologs, with and without internal and external DTDs:
  **0 disagreements** with libxml2 and expat over 46,639 documents. 34 documents that break
  Legal Character in content are set aside, down from 208.

## Follow-up: step 2, Parsed Entity, No < in Attribute Values, No External Entity References

**Decisions** (by the user, before this step):

- **Declarations after an internal parameter-entity reference count**, as in libxml2: the spec
  reads like a processor that reads internal parameter entities, which v1 will do in step 4.
  expat skips them by default and agrees with `xmlwf -p` ([ledger 0008](../ledger/0008.md)).
- **Direct references only.** An entity reached through another entity's replacement text
  comes with step 3, which builds the same reference graph for No Recursion. Each
  constraint then gains a further predicate with the same rule ID.

**Encoding** (`formats/xml/spec/src/entities.rs`):

- `ge_binds(x, n, def)`: the binding declaration of `n` in the internal subset `x` (§4.2: "the
  first declaration encountered is binding") has its [73] `EntityDef` in `def`. It is written
  as `int_subset_without_ge(n) GEDecl(n, def) intSubset`, where `int_subset_without_ge(n)` is
  [28b] without a `GEDecl` named `n` of its own.
  `GEDecl(n, def)` (`ge_decl_def`) takes an `EntityDef` that is also in `def`
  (`entity_def_and`), so that it is [71] for any `def` ([ledger 0009](../ledger/0009.md)).
- The kinds: `unparsed_def` (`ExternalID NDataDecl`), `external_def` (`ExternalID
  NDataDecl?`), and `entity_value_lt`, an `EntityValue` with a `<` among its characters or a
  `CharRef` to `<` (`char_ref_lt`); per §4.5 these are the internal entities whose
  replacement text has a `<` without following other entities.
- Parsed Entity restricts every reference of the document element (`element_in`); the two
  constraints of §3.1 restrict only attribute values (`element_att_in`: [39] with the tags of
  step 1 and plain content). These constraints are not conditional, so the prolog is any
  prolog with internal subset `x` (`prolog_with`).

**Checker** (`interp/entities.rs`):

- The checkers of step 1 now learn the allowed names from an executable test, `okf` with
  `whole_fn(okf, ok)`, instead of a list; step 1 passes "predefined or listed", step 2 "not
  listed".
- The names bound to a kind are found among the declared names of step 1, which suffices
  because each kind is an `EntityDef` (`lemma_binds_declared`); for each, the matcher checks
  `ge_binds` directly, with the content-particle table of the subset built once for all of
  them (`bound_names`). `lemma_star_concat` (`A* A*` is `A*`) shows `entity_value_lt` is an
  `EntityValue`.
- `element_att_in` is checked with `tags_table` and the tags of step 1.
- One search serves the three constraints (`is_kind`), with the same candidate positions as
  step 1 and the prolog check before each element table.

**Evidence:**

- 772 verification conditions in total, 146 in `interp/entities.rs`. 4 mutations caught: a
  character reference to `>` taken for `<`, a bound name never recorded, the name test not
  negated, and the all-references table used for the attribute-value constraints.
- `formats/xml/spec/tests/entities.rs`: unparsed references in content and attribute values; external
  references in attribute values but not content; `<` literally and as decimal, hex and
  zero-padded character references; `&#38;#60;` (no `<` in the replacement text); first
  declaration binding both ways; a declaration after a parameter-entity reference; an
  external subset; an indirect `<`, accepted until step 3.
- `formats/xml/oracle/spike/content_diff.py` adds 13 internal subsets referenced from attribute values,
  and an unparsed entity referenced from content too: 2 disagreements, both ledger 0008, over
  46,684 documents.

## Follow-up: large internal subsets

The checkers of steps 1 and 2 were cubic in the size of the internal subset, and step 2 worse:
for each declaration, the matcher parsed the rest of the subset again (`ge_at`), and for each
name it parsed the whole subset again without that name's declarations (`ge_binds`). The
checkers now build tables once per subset (`subset_tab` in `interp/entities.rs`):

- `tl`: where `intSubset` reaches from the start, with the item ends at each such position as
  a list (`ends_star_lists`);
- `suf`: whether the rest from there is an `intSubset`, computed backwards from the lists;
- `nm`: where `<!ENTITY` starts, the name a `GEDecl` there would declare (`nm_ok`: the run of `NameChar`s after the
  whitespace, `lemma_ge_run_tl`), and the item ends without a `GEDecl` of that name.

The tables take whitespace one character at a time (`sep1`, for `DeclSep`): a star of such
items matches the same strings as `intSubset` (`lemma_star_sep1`), but a run of `w` spaces
has `w` item ends rather than `w(w+1)/2`, which kept both the lists and the passes over them
quadratic in `w`.

A declaration is then one `GEDecl` match followed by a lookup in `suf` (`declares_at`). The
part of `ge_binds` before the binding declaration is a star over the lists, using the lists
without the name where the name is the one bound (`star_lists`, `lemma_pick_ok`). The
specification is unchanged; only `interp/` changed.

The prefilter before the element table also checks that an element can start (`<` and a
`NameStartChar`, `lemma_kind_elem_start`), so the empty subset of a document with a
non-empty one no longer builds a table.

**Evidence** (release build, internal subsets of `n` declarations `<!ENTITY eI 'vI'>`, the
same machine for both columns):

| `n` | subset length | `declared_names_of` before / after | WFC Parsed Entity before / after | `is_document` |
|---|---|---|---|---|
| 60 | 1,120 | 169 ms / 37 ms | 505 ms / 130 ms | 45–58 ms |
| 120 | 2,300 | 1.39 s / 173 ms | 4.97 s / 471 ms | 226–242 ms |
| 240 | 4,820 | 17.9 s / 0.95 s | 59.2 s / 2.6 s | 0.93–1.0 s |

A subset of `w` spaces and `w/50` declarations, the case whitespace one character at a time is
for: WFC Parsed Entity takes 2.3 s, 8.9 s and 35.8 s at `w` = 4,000, 8,000 and 16,000 (with
`DeclSep` items, 15.9 s at 8,000).

On these inputs the timings grow roughly quadratically, and each entity check costs 2 to 5
times `is_document` (Parsed Entity 2 to 3 times, Entity Declared, not in the table, 4 to 5
times). The rest is the matcher's own tables (the content-particle and element tables, which
`is_document` also builds), rebuilt for the subset and for each candidate position. 816 verification conditions in
total, 190 in `interp/entities.rs`, without `rlimit` attributes. 8 mutations caught: the suffix table skipping an item end, the name test dropped from the lists of
`ge_binds`, the prefix table used for the suffix table, `?` taken for the `<` an element
starts with, an item's first end left out of its list, the space branch dropped from the ends
of `sep1`, `sep1` narrowed to the space character alone (`lemma_star_sep1` fails), and the end of
`<!ENTITY` looked for one character early.
