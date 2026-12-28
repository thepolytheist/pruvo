# 0012: The document tree

- **Status:** Accepted (#64); being implemented. PR 2a (#65): `le_norm` and `att_norm` for a given
  declared type, with their checkers (`formats/xml/spec/src/normalize.rs`). PR 2b (#66): the declared type,
  `att_type_of`. PR 3a (#68): defaults and `tree_measures` (`formats/xml/spec/src/defaults.rs`), with the
  checker of `att_default_of`. PR 4a (#69): the raw tree's definitions (`formats/xml/spec/src/tree.rs`). PR 4b.1 (#70): the
  parts of a start tag (`formats/xml/spec/src/interp/tags.rs`). PR 4b.2 (#71): an element's attributes
  (`formats/xml/spec/src/interp/attrs.rs`). PR 4b.3a (#72): the tree is unique up to `merge_text`
  (`formats/xml/spec/src/interp/content.rs`). PR 4b.3b (#74): the builder of the content and the elements
  (`formats/xml/spec/src/interp/build.rs`). PR 4b.4a (#75): the document splits one way
  (`formats/xml/spec/src/interp/split.rs`). PR 4b.4b (#76): a document has at most one raw tree, and its
  executable (`formats/xml/spec/src/interp/doctree.rs`). Ledger 0028 (#78) restates `tag_default_measure`
  so that it can be used. PR 4c.1 (#79): the defaults' charges over given start tags
  (`formats/xml/spec/src/interp/treemeasure.rs`). PR 5.1 and 5.2 (#80): the NS productions and the four namespace constraints over a given raw
  tree (`formats/xml/spec/src/namespaces.rs`). PR 5.3a (#81): namespace processing of the raw tree's elements into
  `model::Element`s, with its checker over the tree's events. PR 5.3b: the document as a
  `model::Document` (`formats/xml/spec/src/docmodel.rs`), with its checker. PR 5.4: `spec_document_result`
  (`formats/xml/spec/src/outcome.rs`), with lemmas that its choices are the document's one split and one
  tree (`formats/xml/spec/src/interp/outcome.rs`); its checker waits for 4b.4c and 4c. PR 4b.4c, part 1 (#86): the fuel bounds of the tree's references
  and of attribute values (`formats/xml/spec/src/interp/treefuel.rs`). Ledger 0029 (#87) amends point 1: every
  rule reads `le_norm(s)`. Ledger 0030 (#88): the tree and attribute values read only legal
  character references. Ledger 0061 amends point 3: each application of a default costs one more; ledger 0062, its name's length too. PR 4b.4c, part 2: the builder finds every tree (`lemma_doc_tree_complete`,
  `doc_tree_full`). PR 4c, part 1 (#90): the tree and the start tags of its document element name
  the same elements, so `tree_measures` is read from the tree's names
  (`formats/xml/spec/src/interp/treetags.rs`). PR 4c, part 2: its checker, `tree_limits`
  (`formats/xml/spec/src/interp/treelimits.rs`). PR 4c, part 3: `tree_guard`, the same limits decided
  from the start tags before the tree is built (`formats/xml/spec/src/interp/tagread.rs`), so the defaults
  are charged before they are copied. The checker of `OUT-OF-SCOPE-UNREAD-ENTITY`, part (A):
  references the document element reads (`formats/xml/spec/src/interp/unread.rs`). Part (B), step 1: two
  readings of the start tags of an element, at any fuels, are equal (`formats/xml/spec/src/interp/tagsuniq.rs`);
  step 2: a reading at any fuel is a reading at a fuel bound computed from the DTD
  (`formats/xml/spec/src/interp/tagfuel.rs`); step 3: the start-tags reader finds the reading whenever there
  is one (`element_tags_full`, `formats/xml/spec/src/interp/tagread.rs`); step 4: its checker, and the checker of the whole rule
  (`unread_b_x`, `out_of_scope_unread_x`, `formats/xml/spec/src/interp/unread.rs`). `tree_guard` then decides the tree's
  limits exactly from the start tags, with or without a tree (`element_tags_full`), so the
  end-to-end checker needs no tree for that rule. The end-to-end checker of `spec_document_result`,
  `interp::outcome::document_result`, each rule by its own checker; an accepted document carries
  its `model::Document` (a document passing every rule has a tree, proven below). Toward building no tree over the budget: a document with a tree reads every
  reference its document element reaches, and every reference its defaults reach, so it does not
  break `OUT-OF-SCOPE-UNREAD-ENTITY` (`lemma_tree_not_out_of_scope`, `formats/xml/spec/src/interp/notree.rs`).
  The existence half of point 8: a document that passes the XML 1.0 rules and does not break
  `OUT-OF-SCOPE-UNREAD-ENTITY` has a tree (`lemma_tree_exists`, `formats/xml/spec/src/interp/treeexists.rs`).
  Its attribute values normalize (`formats/xml/spec/src/interp/normexists.rs`), every start tag has its
  attribute list (`formats/xml/spec/src/interp/attrsexist.rs`, with the default values' legality and
  references from `formats/xml/spec/src/interp/dfltlegal.rs` and `dfltnorm.rs`), and the content has a tree
  trace (`formats/xml/spec/src/interp/ctrace.rs`, `tagsexist.rs`, `tagsok.rs`). `document_result` uses it:
  an accepted document always carries its `model::Document`. Toward a names-only pass: rule
  `NS-P-7-QNAME` over the tree is decided by the start tags and the defaults of their types
  (`lemma_tree_qnames_tags`, checked by `tree_qnames_x`, `formats/xml/spec/src/interp/treenames.rs`). Likewise `NS-P-4-NCNAME` over the tree is decided by the PIs of the content, read with the references in place (`lemma_tree_pis`, `formats/xml/spec/src/interp/treepis.rs`), checked by `tree_pis_x` (`formats/xml/spec/src/interp/pitread.rs`). `document_result` uses both, with the comments and PIs around the document element read from the prolog (`docmodel::doc_miscs`), so it builds no tree before the budget over the tree passes (`name_rules_x`).
- **Date:** 2026-12-04
- **Plan step:** Phase 1, steps 5 and 6 (plan §4): normalization and the spec's `Ok(tree)`
  result; the prerequisite of decision 0011's namespace constraints

## Context

The spec decides well-formedness, but it does not yet say what a well-formed document
*is*. The data model (`model::Document`, decision 0002) is there, but nothing builds one.
Three things block it:

- **No expansion into a tree.** The only expansion is `doc_expansion` (decision 0006), a flat
  string: character references become characters, so `&#60;` and `<` look the same, and the
  string cannot be parsed again.
- **No normalization.** Neither line-end normalization (§2.11) nor attribute-value
  normalization (§3.3.3) is specified. `model::Attribute::value` and `model::Node::Text` are
  documented as normalized, but nothing defines that.
- **No defaults.** Attributes defaulted from the DTD as read (§3.3.2) are not applied.
  `dtd_roots` (decision 0009) already finds the attribute-list declarations that are read and
  processed.

Decision 0011's four namespace constraints are stated over this tree (decision 0011, point 3).
The canonical output, plan step 7, compares this tree with the W3C suite's output files.

## What the reference parsers produce (libxml2 2.15.4, expat 2.11.0)

Probed in the pinned images. expat is shown as `xmlwf -d`, James Clark's canonical form, which
is the form of the W3C suite's output files. libxml2 is shown as `xmllint --noent --nonet
--c14n`. Both escape characters in their own way, so the table gives the values.

| Document | Both produce |
|---|---|
| `<a x="  a   b "/>` | `x` is `␠␠a␠␠␠b␠`: undeclared, so `CDATA`, kept as written |
| `<!ATTLIST a x NMTOKENS #IMPLIED>`, the same `<a>` | `x` is `a␠b`: not `CDATA`, so trimmed and collapsed |
| `<!ATTLIST a x ID #IMPLIED>`, `<a x=" k "/>` | `x` is `k` |
| `<!ENTITY e "x&#9;y">`, `<a x="&e;"/>` | `x` is `x␠y`: the tab is literal in the replacement text, so it becomes a space |
| `<a x="x&#9;y"/>` | `x` is `x` tab `y`: a character reference adds its character |
| `<a x="a`LF`b`CR LF`c`CR`d"/>` | `x` is `a␠b␠c␠d`: the line ends are normalized first, then each becomes a space |
| `<!ATTLIST a x CDATA "d" y NMTOKEN " t ">`, `<a/>` | `x="d" y="t"`, both defaulted |
| `<!ATTLIST a x CDATA "1"><!ATTLIST a x CDATA "2">`, `<a/>` | `x="1"`: the first declaration binds (§3.3) |
| `standalone='yes'`, an external subset, an internal `ATTLIST` default | applied |
| `<a>a`CR LF`b`CR`c&#13;d</a>` | `a`LF`b`LF`c`CR`d`: a CR written in the document is normalized, a CR from a reference is not |
| `<a><![CDATA[x<y]]>z<!--c--><?p d?></a>` | the text `x<yz`, then the PI. libxml2 keeps the comment; `xmlwf -d` drops all comments |
| `<!ENTITY e SYSTEM "e.ent">`, `<a>x&e;y</a>`, not fetched | `xy`: the reference is dropped |

Where they differ:

| Document | libxml2 | expat |
|---|---|---|
| `%u;` (external, unread), then `<!ATTLIST a x CDATA "d">`, `<a/>` | applies the default | does not apply it (§5.1). This is the split of ledger 0017 |

## Decision (proposed)

**1. Line ends first (§2.11).** `le_norm(s)` maps each CR LF pair, and each CR not followed by
LF, to LF. The tree is built from `le_norm(s)`. *Amended by ledger 0029:* every verdict rule reads
`le_norm(s)` too, as §2.11 describes ("as if it normalized all line breaks ... before parsing").
The text below records the original choice, to keep the rules on `s` with a lemma that the two
agree; that lemma turned out to need the origin of every CR through the DTD reading and expansion,
and is not needed now. The verdict rules originally kept reading `s` as it is,
which is safe for the well-formedness rules because the grammar treats CR and LF alike: both are
`Char` and both are `S`. A lemma would have shown that `s` and `le_norm(s)` get the same verdict from
every rule except the expansion budget.

The budget is the exception. A literal CR LF in an entity value counts as two characters in the
measures of `s` and as one in those of `le_norm(s)`. So `spec_expansion_result` can report a size
limit for `s` and not for `le_norm(s)`. The budget stays measured on `s`, as written. Since
`le_norm` never lengthens a text, a document within budget on `s` is within budget on
`le_norm(s)`. That monotonicity is a lemma too. It is not enough to bound the tree, which also
holds every application of a default (decision 3).

**2. Attribute-value normalization (§3.3.3).** `att_norm(x, t, v)` is the normalized value of
the [10] `AttValue` `v`, read with the declarations `x`, for an attribute of declared type `t`.
It follows the text's algorithm step by step, as a traced grammar over `att_value_t` with these
emitters:

- a literal white-space character (space, tab, LF, CR) becomes a space. After `le_norm` a CR
  can still be literal in a replacement text, where `&#13;` in an entity value put it;
- a character reference adds its character (`char_of_ref`), not a space;
- an entity reference adds its replacement text, normalized the same way, recursively, at
  depth `f` as in `exp_at`;
- any other character is kept.

Then, if the declared type is not `CDATA`, leading and trailing spaces are removed and each run
of spaces becomes one. The declared type is that of the first binding declaration of the
attribute for the element type, in the DTD as read and processed (`dtd_roots`, §5.1). An
undeclared attribute is `CDATA`, as for any processor that has not read a declaration.

**3. Defaults (§3.3.2).** For an element of type `n`, each attribute that the first binding
declarations for `n` give a default value (a plain default or `#FIXED`) is added if the tag does
not specify it. The added attributes:

- are `specified: false`;
- come after the specified attributes, in declaration order;
- are normalized for their declared type;
- have their entity references bound over the declarations read before their `AttlistDecl`
  (decision 0009).

A declaration after an unread parameter-entity reference is not processed (§5.1), so its
defaults are not applied. This follows expat; ledger 0017 records that libxml2 differs.

**Each application of a default is charged to the budget.** The document's measures (decision
0006, ledger 0022) charge the expansion of a default value once, when its declaration is
processed. The tree copies that value into every element of the type that omits the attribute.
So a default whose references expand to a large text, applied to many elements, would give a tree
far larger than the budget allows: the amplification the budget exists to stop. The tree's
measures `tree_measures(s, m)` therefore combine:

- the document's measures `doc_measures`;
- for every element and every default applied to it, the measure of that one default value,
  once per application, with counts and sizes adding up as for references side by side
  (`combine_measures`).

That per-default measure, `default_measure(r, a, m)`, is new. It is taken over the binding prefix
of the default's `AttlistDecl` `r` (its `DefaultRoot`, decision 0009), the same prefix in which
its references bind. It measures only the default of attribute `a`:

- its depth and count are those of its references, as in `root_measure`;
- its size is the value as written between its quotes, references included, plus every
  replacement text the expansions of its references copy (as `measure_with` counts them). That
  bounds the whole value before the spaces of a non-`CDATA` type are collapsed (its literal
  characters and the full expansion of its references), so it bounds both the applied value,
  which collapsing can only shorten, and the work of expanding the references again for each
  element. It charges more than that length by the references' own spelling: a stricter limit,
  never a looser one, and simpler to state and check. The builder may share the expansion, but
  the charge does not depend on it. (Amended in PR 4a; PR 3a, #68, defined it so.)
- one more, for the attribute the application adds to the element ([ledger 0061](../ledger/0061.md)):
  without it an empty default costs nothing, and a tree within the budget could hold as many
  defaulted attributes as elements times defaults;
- the attribute's name, which the application copies onto the element
  ([ledger 0062](../ledger/0062.md), in `att_default_measure`, where the name is known): without
  it a long name costs one per element, and the budget would not bound the tree's characters.

`root_measure` (decision 0009)
measures every default of the declaration together. That is right for charging a declaration once
when it is processed, but it would overcharge an element that specifies some of those attributes
and receives only the others' defaults.

A default without references still costs its length on every application. A literal value
written in a tag costs nothing, because it is part of the input and the input bounds it. A
default's literal text is written once and copied into every element that receives it. Without
this charge, a 64 KiB literal default applied to 50,000 elements would give more than 3 GB of
attribute values from about 264 KiB of input. The tree's limits are checked against
`tree_measures` (decision 7). Sharing one expanded value
between elements was the alternative. It bounds the work of a parser that shares, but not the
tree the spec describes, nor any output written from it.

**4. The raw tree.** A new module `formats/xml/spec/src/tree.rs` defines `RawElement` with:

- the name as written;
- the attributes, each with its name, normalized value and `specified`;
- children, which are elements, maximal text runs, comments and PIs.

The raw tree is the document element of `le_norm(s)` read through a traced grammar for [39] that
transcribes `element_t`. Each element node wraps the trace of its content, through a new
combinator `t_wrap` in `traced.rs`. Text is character data, CDATA section content and the
characters of character references, merged into maximal runs. A reference to an internal entity
in content brings in the nodes of its replacement text, read as [43] `content`, at depth `f`. A
predefined entity the subset does not declare is its character (§4.6). Comments and PIs are
kept, both in the document element and in the replacement texts it reads.

**5. References the tree cannot hold.** A reference can name an external parsed entity, which
v1 does not fetch, or be an undeclared name where WFC Entity Declared does not apply (an unread
external subset, `standalone='no'`). This holds wherever the reference is read: in content, in a
specified attribute value, in a default value applied to an element, or in a replacement text
read from any of these. Neither the raw tree nor `att_norm` has a replacement text for it. In
content, neither parser fails on these: both drop the reference. In an attribute value, WFC No
External Entity References already rejects an external entity, which leaves the undeclared name,
as in `<!DOCTYPE a SYSTEM "x.dtd"><a x="&missing;"/>`. Decision 0002 left the Infoset's unexpanded entity reference items out of the
model and said external entities are rejected. AGENTS.md asks for a defined rejection of
anything out of scope. So such a document is rejected with a new rule ID,
`OUT-OF-SCOPE-UNREAD-ENTITY`. It comes after the XML 1.0 rules and decision 0011's name rules,
and before the namespace constraints, in the order of decision 7. It is not reported as not
well-formed.

The model's `Outcome` has no variant for "well-formed but outside v1". The rule goes in
`NotWellFormed` until a decision adds one. That would be a change to `Outcome`, with a ledger
entry, and it is left for review here (see Points to check).

*Amended by [decision 0031](0031-unsupported-outcome.md):* the outcome is now
`Unsupported(OUT-OF-SCOPE-UNREAD-ENTITY)`, at the same place in the order.

**6. The document.** The raw tree becomes a `model::Document` by namespace processing (NS §6):

- names split into prefix and local part;
- prefixes resolved against the in-scope declarations, with `xml` bound implicitly;
- `xmlns` and `xmlns:*` attributes moved to `namespace_attributes`;
- `in_scope_namespaces` filled in.

The namespace constraints of decision 0011 are predicates over the raw tree with its in-scope
declarations. The `XMLDecl` becomes `xml_declaration`, and the prolog's and epilog's comments
and PIs become `misc_before_root` and `misc_after_root`.

**7. The outcome.** A new `spec_document_result(s, b) -> model::Outcome` composes everything, in
order:

1. the XML 1.0 rules, in the order the harness uses today (`formats/xml/oracle/examples/suite_check.rs`),
   ending with `spec_expansion_result` and its budget;
2. decision 0011's name rules;
3. `OUT-OF-SCOPE-UNREAD-ENTITY`;
4. the budget over `tree_measures` (decision 3): `ResourceLimit` for the first limit (depth,
   count, size) they exceed;
5. the namespace constraints;
6. `Accepted(document)`.

Every rejection names its rule, and every outcome is a value of `model::Outcome`.

**8. The tree is a relation, then a function.** `doc_tree(s, d)` relates a document to its
tree, as `doc_expansion` does to its expansion. A lemma shows that a document has exactly one
raw tree when it passes every check before the tree in decision 7: the XML 1.0 rules and the
budget (`spec_expansion_result` within budget), decision 0011's name rules,
`OUT-OF-SCOPE-UNREAD-ENTITY`, and the budget over `tree_measures`. A second lemma bounds the size
of that tree by `tree_measures` and the length of `s`, as T4a bounds the expansion. The budget alone is not enough: a document within budget can
still hold an unread reference, and decision 5 rejects it because no tree holds it. The proof
builds on T4a's existence of the expansion and on the uniqueness of traces (`interp::refscan`). The executable builder in `interp/tree.rs` is proven equal to it.

**Rule IDs.** One new ID, `OUT-OF-SCOPE-UNREAD-ENTITY`.

## Alternatives considered

- **Parse the flat expansion again.** `doc_expansion` cannot tell `&#60;` from `<`, so no
  reparse of it gives the tree.
- **Drop unread references, as both parsers do.** The Infoset would report an unexpanded entity
  reference item there. Dropping it silently gives a tree that claims to be complete when it is
  not. Decision 0002 chose rejection.
- **Apply defaults after the §5.1 cutoff, as libxml2 does.** §5.1 says the declarations after an
  unread parameter-entity reference are not processed. expat and the spec's reading of the DTD
  already follow it.

## Points to check in review

- **`OUT-OF-SCOPE-UNREAD-ENTITY` as a `NotWellFormed` rule** (decision 5), or a new `Outcome`
  variant such as `Unsupported(rule)`. The variant is more honest, but it changes `Outcome`,
  which needs a ledger entry.
- **The verdict on `s` and the tree on `le_norm(s)`** (decision 1), with a lemma that the two
  agree, or every rule restated on `le_norm(s)`.
- **Comments in the tree.** Both the model and libxml2 keep them. `xmlwf -d` drops them because
  James Clark's canonical form has no comments. That choice belongs to the canonical form
  (decision 0013), not to the tree.

## The PRs

1. This record.
2. `le_norm` and `att_norm`, with declared types from the DTD as read. These are new items,
   with their checkers. In two parts: 2a, `le_norm` and `att_norm` for a given declared type;
   2b, the declared type of an attribute from the DTD as read.
3. Defaults: the attribute list of an element type, from `dtd_roots`, and `tree_measures`. In two
   parts: 3a, the definitions, with the checker of the default value of an attribute; 3b, the
   checker of `tree_measures`.
4. The raw tree: `t_wrap`, the tree grammar for [39], expansion into content,
   `OUT-OF-SCOPE-UNREAD-ENTITY`, and the executable builder. With the checker of `tree_measures`
   (3b), which reads the same start tags. In three parts: 4a, the definitions; 4b, the builder;
   4c, the checker of `tree_measures`. The builder comes in steps: 4b.1, the parts of a start tag;
   4b.2, the attributes of an element; 4b.3, the content and the elements; 4b.4, `doc_tree`.
   Step 4b.4 is in three parts: 4b.4a, the proof that a document splits one way (its internal
   subset and document element in `expansion::doc_split_raw`) and its executable; 4b.4b, the
   executable `doc_tree` and the proof that a document has at most one raw tree; 4b.4c, the fuel
   bounds, so that the executable finds the tree whenever there is one: the existence half of
   point 8. The definitions of 4c and PR 5 do not depend on 4b.4c, nor do checkers that
   work on a tree or start tags the builder has found: the namespace constraints over a given
   raw tree, and the defaults' charges over given start tags. Those come first. What needs
   4b.4c is any checker proven equal to a result over every document within budget: the checker
   of `tree_measures` (whose start tags are read through references within a fuel bound, as the
   tree's are) and of `spec_document_result`. Each must find the tree, or the start tags,
   whenever there is one. They come after it. It is in three parts: the entities a document
   reaches read their nodes within a fuel bound from the length of the DTD as read (as T4a's
   `lemma_reachable_good`); every start tag has its attributes; and the content has a trace in the
   builder grammar.
   Step 4b.3 is in two parts: 4b.3a, the proofs that content, elements and the nodes a
   reference reads have one trace up to `merge_text` (an empty `CharData` may be read as an empty
   text node or as nothing); 4b.3b, the builder of the content and the elements.
5. Namespace processing into `model::Document`, the namespace constraints (decision 0011, PR 5),
   and `spec_document_result`. In parts: 5.1, the NS productions [1] to [4] and [7] to [11]
   (from decision 0011's PR 2), which split a name into prefix and local part; 5.2, the four
   namespace constraints over a given raw tree, with their checkers; 5.3, namespace processing
   into `model::Document`, in two parts: 5.3a, the elements (`ns_root`), and 5.3b, the XML
   declaration and the comments and PIs around the document element; then
   `spec_document_result`, whose checker waits for 4b.4c.
6. Decision 0013, the canonical form: compare the tree with the W3C suite's output files and
   with expat's `xmlwf -d`.
