<!-- eli5:generated commit=c96b8e7 -->
# The checkers and their proofs (`interp`)

These are the runnable versions of the spec: functions that take real text and answer the spec's questions, together with the machine-checked proofs that their answers are exactly the spec's.

## Where it fits

- Up one level: [the spec](../ELI5.md), which holds the definitions these must match. Each
  file here mirrors the spec file with the same name: `interp/element.rs` checks
  `element.rs`, and so on.
- Called by the [oracle](../../../oracle/ELI5.md) examples (for example `check_expansion`,
  `check_int_subset`, `is_document`) and by the tests in `formats/xml/spec/tests/`.
- The verified parser (`formats/xml/parser/`) is proven equal to the spec, not to these checkers, though it
  reuses their lemmas and result types. These are the slow, obviously-correct reference.

## What's inside

Besides one checker module per spec module, a few files hold shared machinery. Four of them
(`wends.rs`, `ends.rs`, `grammar.rs` and `depth.rs`) live in [`core/src/interp/`](../../../../../core/src/interp/mod.rs),
so that later formats can use them too, and appear here under the same names:

- `wends.rs`: a generic matcher. For each grammar combinator it computes every place a match
  can end. A checker for a production is then just the production rewritten with these
  functions, and the proofs come for free. Its answers are windows (decision 0015): instead of
  one yes/no for every position in the input, it keeps a stretch that holds every place a
  match ends, often no wider, so an answer with no matches can take no room. The stretch is not
  always trimmed: it can start before the first match, and a stretch of only "no"s also means
  no match. Every checker uses it: the leaves, the
  declarations, the element tables of `element.rs` (the generic `w_tags_items_table`, whose
  rows `element_table`, `unique_att_spec_table` and `entities.rs`'s `element_in_table` hand
  on, and `element_match_table`, built by its own loop for Element Type Match; their windows
  go to `document.rs`, `split.rs`, the entity layer and the tree readers in `build.rs`,
  `tagread.rs` and `pitread.rs`), and the content-particle tables
  (`cp_wtable` in `element_decl.rs`, `cp_wtable_n` in `nsnames.rs`, one window between `>`s at
  a time). An entry point whose callers cannot bound the input's length first calls
  `len_below_max`.
- `ends.rs`: what an answer means (`is_ends`: the matches from one start position, as one
  yes/no per position) and the lemmas about concatenation and repetition that the matcher's
  proofs use. The older matcher that answered with a full yes/no list was removed once nothing
  used it.
- `grammar.rs`, `traced.rs`, `depth.rs`: general lemmas about the combinators, traced grammars
  and depth-layered rules.
- `unique.rs`: proofs that a piece of grammar can end in only one place (`det`). This is how
  "there is only one way to read this text" is proven.
- `refscan.rs`, `refgraph.rs`, `simtrace.rs`: find the entity references in text, build the
  graph of which entity refers to which, and relate the different traces of one text.
- `entities.rs`, `params.rs`, `fuel.rs`: the entity layer. This includes `check_expansion`, the
  verdict on a document's entities and its resource budget, and the proof that reading the
  DTD always finishes.
- `bind.rs`: the proofs behind the parser's Bind stage (decision 0019). The reading of a text
  depends on the declarations before it only through which names are bound to internal
  entities, and to what text (the frame lemma). Three rules say when a successful reading from
  one state reads the same from a later one, each on a stack whose extra entities the reading
  never looks up:
  - without holes (unread references), with the same cutoff flag, in a later state made of the
    earlier state, then the reading's output, then extra declarations (the cache lemma);
  - with holes, in a state where every name resolves the same way (the agreement lemma);
  - with holes, in a state that binds the same names to the same internal entities and declares at
    least as much, if the reading itself bound no new name to an internal entity (the
    internal-agreement lemma).

  Neither kind of reused reading loops back to an entity currently being read. Other lemmas say
  what one declaration or a run of white space declares, that cleanness carries over to a state
  that answers the same questions and declares at least as much, and that it does not depend on
  the fuel when the fuel suffices.
- `measure.rs`, `t4a.rs`: the proof of theorem T4a, which says that staying within the budget
  really bounds how much expansion can produce.
- `normalize.rs`, `defaults.rs`, `tags.rs`, `attrs.rs`, `content.rs`, `tree.rs`: the document
  tree: attribute values, defaults, start tags, an element's
  attributes, and proofs that each document has only one tree.
- `treel.rs`, `build.rs`: the tree builder. `treel.rs` restates the tree grammar the way the
  builder reads it (attributes within a fuel bound, only legal character references) and proves
  it is a part of the spec's. `build.rs` walks an element and returns its node as a list of
  events (start, end, text, comment, PI), proven to be exactly what that grammar reads
  (`element_events`).
- `split.rs`: where a document's parts are. It proves that the prolog, the internal subset and
  the document element can be found only one way, and finds them (`document_split`).
- `treemeasure.rs`: what the defaults cost. Each default value an element receives is charged to
  the expansion budget; this file computes those charges for given start tags, capped as the
  budget checks need them (`tag_summary`, `tags_summary`).
- `doctree.rs`: the document's tree. It proves a document has at most one, and builds it
  (`doc_tree_events`) from the parts `split.rs` finds and the events `build.rs` makes. The
  builder reads references nested only up to a fuel bound it is given, so with too little fuel it
  returns nothing even when the document has a tree.
- `treefuel.rs`: how much fuel is enough. The names whose references can be read grow as the fuel
  grows, and each step depends only on the step before, so they stop growing after at most as many
  steps as there are names. At that fuel every tree, and every attribute value, is read, and since the
  tree reads only legal character references, as the builder does (ledger 0030), the builder finds it
  (`lemma_doc_tree_complete`). `tree_fuels` computes those fuels from the document, and
  `doc_tree_full` builds its tree with them: it returns nothing exactly when the document has no
  tree.
- `treetags.rs`: the tree and the start tags name the same elements. The budget counts the
  defaults applied to each start tag of the document element (`defaults::tree_measures`), which
  the tree does not keep. This file proves that any reading of those start tags, at any fuel,
  names the same elements, with the same specified attributes, in the same order, as the tree
  does, and that one such reading exists (`lemma_tree_tags`). So the tree's measures are the
  document's own measures (`doc_measures`) combined with the measures of the defaults its
  elements receive, and those depend only on the tree's names, read over the DTD and the
  `standalone` flag (`lemma_tree_measures_names`). The same `<r/>` costs more when the DTD gives
  `r` a default.
- `treelimits.rs`: the budget over the tree, checked. It reads the names from the tree builder's
  events, sums the defaults of each element as `treemeasure.rs` does for start tags, adds the
  document's measures (`entities::doc_summary`), and says which limits the total exceeds
  (`tree_limits`, which matches `outcome::tree_exceeds`). `tree_guard` decides the same limits
  before any tree is built: it reads the names from the start tags alone (`tagread.rs`), so a
  long default repeated on many elements is charged, never copied. Its answer is exactly
  `tree_exceeds`, even for a document with no tree: the start tags have one reading, and the
  reader finds it (`element_tags_full`).
- `treenames.rs`: rule `NS-P-7-QNAME` over the tree, from the start tags alone. Every element
  of a tree has the attributes of some start tag (`lemma_tree_ta`), so the tree's element and
  attribute names are `QName`s exactly when, for every start tag in the reading, its names and the
  names of the defaults of its type it does not specify are (`tag_qnames`,
  `lemma_tree_qnames_tags`). `tree_qnames_x` checks that one tag at a time, without building the
  tree; `document_result` uses it (`outcome.rs`).
- `treepis.rs`: the same for rule `NS-P-4-NCNAME` (PI targets). It reads the document element's
  content as its PIs, with each reference read in place, as `defaults::tag_element_t` reads the
  start tags (`pi_element_t`, `pis_at`; a proof device in `interp/`, not a spec definition). Any
  such reading agrees with the tree on whether every PI target is an `NCName`, and the tree has
  one (`lemma_tree_pis`).
- `pitread.rs`: the reader of that PI reading, `tagread.rs` with PIs as the items
  (`element_pis`), and `tree_pis_x`, which checks `NS-P-4-NCNAME` over the tree from it without
  building the tree. It reads at the fuel that covers the tree (`treefuel::covering_len`), so it
  finds the PIs of every document that has a tree. `document_result` uses it (`outcome.rs`).
- `typematch.rs`: Element Type Match in the replacement texts read in content
  (`entities_element_type_match_x`, ledger 0042). It walks the reference graph from the
  document element's references, as `unread.rs` does, and checks that each replacement text read
  in content is content whose elements end with their own names (`element.rs`,
  `is_content_type_match`). `document_result` uses it right after the expansion.
- `unread.rs`: the checker of `OUT-OF-SCOPE-UNREAD-ENTITY` (`out_of_scope_unread_x`). Part (A):
  does the document element read, directly or through replacement texts, a reference with no
  replacement text (an external entity, an undeclared name that is not predefined, or a declared
  internal entity whose value has no replacement text, such as one with an illegal character
  reference)? It searches
  the reference graph of `refgraph.rs` from the element's references (`unread_a_x`). Part (B): does
  an element receive a default, for an attribute its tag does not specify, whose value reads such a
  reference over the declarations read before its `AttlistDecl`? It reads the elements from their
  start tags (`tagread.rs`), so it builds no tree (`unread_b_x`).
- `notree.rs`: a document that breaks `OUT-OF-SCOPE-UNREAD-ENTITY` has no tree, shown the other
  way round: in a document with a tree, every reference is read. A tree reads each reference in
  content through its replacement text (`good_c`) and each one in an attribute value through its
  normalized text (`good_a`); a simulation turns the tree's trace into a trace of the element's
  references in which every one is read, and the references of a string have one trace
  (`refscan.rs`), so it is that one. Part (A), the references the document element reaches:
  `lemma_tree_no_unread_a`. Part (B), the defaults: a second simulation gives the element's start
  tags with the tree's attributes, those start tags are the only ones (`tagsuniq.rs`), so every
  default they receive is normalized and its references are read (`lemma_tree_no_unread_b`).
  Together, `lemma_tree_not_out_of_scope`. This is the first step of building no over-budget tree
  in `document_result`.
- `treeweight.rs`, `wsim.rs`, `dweight.rs`: how much a tree weighs (decision 0022, the first half
  of T4c). A normalized attribute value is at most its text plus the size of its references'
  measures (`treeweight.rs`, as T4a bounds an expansion). A simulation like `notree.rs`'s turns the
  tree's trace into its element's references, with the weight of every event, element type and
  specified attribute at most three times the text and those measures (`wsim.rs`). The defaulted attributes
  weigh at most what the budget charges for applying them (`dweight.rs`). Together, a document within
  budget has a tree whose events weigh at most three times its text and its budget's size
  (`dweight::lemma_tree_weight`), which the parser needs for its namespace stages.
- `normexists.rs`, `attrsexist.rs`, `dfltlegal.rs`, `dfltnorm.rs`, `tagsexist.rs`, `ctrace.rs`,
  `tagsok.rs`, `treeexists.rs`: the other direction. A document that passes the XML 1.0 rules and
  does not break `OUT-OF-SCOPE-UNREAD-ENTITY` has a tree (`treeexists::lemma_tree_exists`). In
  order:
  - `normexists.rs`: an attribute value normalizes when every reference it reaches is read. A
    reference read in an attribute value that reaches no unread one has a normalized text
    (`lemma_reached_att_norm`), by induction on the depth of its expansion (`t4a.rs`).
  - `attrsexist.rs`: a start tag has its attribute list when its values and its unspecified
    defaults normalize (`lemma_tag_attributes_exist`). The defaults are listed by walking the
    declarations in order, and each declaration from its start.
  - `dfltlegal.rs`: a default value's references are among its declaration's
    (`lemma_default_refs_in`), and its character references are legal. Every declaration the
    reading of the DTD records is written whole into the DTD as read, after whole declarations
    and white space (`lemma_roots_in_text`), so it is one piece of the reading that WFC Legal
    Character checks (`lemma_root_legal`, with `unique.rs`'s alignment).
  - `dfltnorm.rs`: so a default value whose references reach no unread one normalizes
    (`lemma_default_has_norm`).
  - `tagsexist.rs`: the document element has a reading of its start tags
    (`lemma_doc_tags_exist`), from T4a's expansion.
  - `ctrace.rs`: a trace of content that keeps start tags, character references and entity
    references as items (`c_element`). It is built from the start-tag reading, and checked
    against the reference traces.
  - `tagsok.rs`: each tag's values' references are among the tag's (`lemma_tag_values`), so its
    specified values normalize (`lemma_spec_ok`); its defaults normalize because part (B) of
    `OUT-OF-SCOPE-UNREAD-ENTITY` does not hold (`lemma_defaults_ok`).
  - `treeexists.rs`: a `c_element` trace whose tags have attributes, whose character references
    are legal and whose references read nodes gives a tree trace (`lemma_c_tree_at`). Every
    reference the document element reaches in content reads nodes (`lemma_nodes_exist`, by
    induction on the depth of references), so the document has a tree.
- `tagsuniq.rs`: two readings of the start tags of an element, through references followed to any
  depths, are equal (`lemma_tags_unique`). Part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY` asks whether
  some reading, at some fuel, qualifies; any two that exist give the same list. That one exists is
  a separate matter (`tagfuel.rs`).
- `tagfuel.rs`: how much fuel those start tags need. As `treefuel.rs` does for the tree, the names
  whose references read start tags stop growing. A name with no replacement text reads none from
  fuel 1 on, and after that each step adds a name that has one. So a reading at any fuel is also a
  reading at `all.len() + 1`, and at any fuel above, when `all` lists every name with a replacement
  text (`lemma_tags_at_bound`, `lemma_tags_at_fuel`).
- `tagread.rs`: reads the start tags of an element, following references in content, without
  building attribute values. Both directions are proven: what it returns is a reading of the start
  tags (`defaults::tag_element_t`), and it returns one whenever one exists at its fuel.
  `element_tags_full` runs it at `treefuel::covering_len`, a fuel past the bound, so it returns
  nothing exactly when there is no reading at any fuel.

- `nsnames.rs`: the checkers for the DTD's names. One flag picks the mode: qualified names for
  element and attribute names, or names without a colon for all the others. Content models nest,
  so as in `element_decl.rs` they are matched with a table built one nesting level at a time.

- `outcome.rs`: proofs that the whole-document outcome's choices are the document's one split and
  one tree, and the checker of the two namespace name rules on a whole document (`ns_names_x`):
  the DTD side at the one split (`nsnames.rs`), the tree side on the one tree (`namespaces.rs`,
  `docmodel.rs`). `document_result` checks the whole outcome: each rule in order by its own
  checker, among them unread references (`unread.rs`) and the tree's budget, from the start tags
  (`treelimits.rs`, `tree_guard`). It builds no tree before the budget over the tree passes: the
  name rules come from the start tags, the content's PIs and the prolog (`name_rules_x`, with
  `treenames.rs`, `pitread.rs` and `docmodel::doc_miscs`). An accepted document carries its
  `model::Document`: a document that passes the rules has a tree (`treeexists.rs`), so the builder
  always finds it.
- `tracerel.rs`, `treeitems.rs`, `itemreach.rs`: proofs, with no checker, for the parser's
  stages after expansion. `tracerel.rs` relates two readings of the same element-shaped grammar
  (start tags, PIs or references as the items). `treeitems.rs` shows that a property holds of every
  start tag (or PI) the expanded document reads exactly when it holds of the element's own ones and
  of those of each replacement text it reaches in content (`lemma_items_closed`), and
  `itemreach.rs` says which texts those are, from the element's references (`content_reach`).
- `canonical.rs`: writes an accepted document out in the canonical form (`canonical_x`, equal to
  `canonical` for the `model::Document` the document's events stand for). It walks the root
  element's events with a stack of open element names (`walk`; `lemma_walk_node` shows this
  writes what `node_out` writes), and sorts each start tag's attributes with the spec's own
  insertion sort. `lemma_sort_atts` shows that sort orders the attributes and keeps them all.

## The contract every checker states

Each checker promises `r == <spec fn>(...)`: equality, not just "if it says yes, the spec
agrees". When a checker works under a limit (for example a fuel bound on how deeply
entities nest), it is proven equal to a version of the spec with that limit, plus a lemma
connecting the limited version to the full one. Search for names ending in `_l` and for
`lemma_*_unique`.

## Gotchas

- **The proofs only count under Verus.** `cargo test` runs the checkers but doesn't check
  any proof. Run `cargo verus verify` for that.
- **Size is uneven.** `entities.rs` alone is more than 9,000 lines. Read a file's top-of-file
  comment and its `pub fn` signatures before diving in.
- **Some top-of-file comments lag behind.** For example, `attrs.rs` says it holds only the
  defaults so far, but it also builds an element's whole attribute list (`tag_attributes_of`).
  Trust the `pub fn` contracts over the comments.
- **Resource limits are separate.** Checkers that read replacement text assume the document
  is within the expansion budget. Each says so in its doc comment, so check the budget first
  (`check_expansion`).
