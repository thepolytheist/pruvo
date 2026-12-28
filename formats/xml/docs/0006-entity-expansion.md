# 0006: Entity expansion, No Recursion and the expansion budget (T4a)

- **Status:** Proposed: the definitions and the T4a statement are for review; proofs follow
- **Date:** 2026-12-01
- **Plan step:** Phase 1, step 4 (plan §4); step 3 of [decision 0005](0005-entity-declared.md);
  theorem T4 (plan §6.2)

## Context

Plan §4 step 4 asks for entity expansion "specified semantically, not operationally:
replacement text, recursion prohibition (`WFC-NO-RECURSION`), and a parameterized expansion
budget as part of the spec's result type", so that billion-laughs safety is a theorem. The
data model (decision 0002) already has the outcome `ResourceLimit(Limit)` with three kinds:
expansion depth, total size and count. Decision 0005 left this as its step 3, with the indirect
references of the constraints of its steps 1 and 2.

The plan's T4 is about the parser: "output size and work are ≤ f(input length, budget)". There
is no parser yet, and no tree construction to produce `Accepted(Document)`. So T4 is split:
**T4a**, a bound the spec itself guarantees, stated now and frozen once reviewed, and **T4b**,
the parser's work bound, stated with the parser (Phase 3).

## Decisions (by the user, before this step)

1. **The budget is three absolute limits**, a parameter of the spec: `Budget { max_depth,
   max_count, max_size }`, one per `Limit` kind. No amplification ratio.
2. **Well-formedness first.** Every constraint is decided per entity, without expanding the
   document. `ResourceLimit` is the outcome only for a document that satisfies them all but
   whose expansion exceeds the budget.
3. **The statement first.** This PR holds the definitions and the T4a statement, without
   proofs, for review against the W3C text. Then: checkers and their proofs; the T4a proof
   with a billion-laughs benchmark; the indirect references of Entity Declared, Parsed Entity
   and No External Entity References.

## Encoding

### Traced grammars (`formats/xml/spec/src/traced.rs`)

Counting expansions needs the references of a string, with multiplicity, and only the real
ones: a `&x;` inside a CDATA section, a comment or a PI is not a reference. A scan for `&` gets
this wrong; the grammar gets it right. So the combinators of `grammar.rs` are lifted to
**traced grammars**: `Traced<A>` relates a string to the sequence of values its parts emit
(`t_lang`, `t_cat`, `t_alt`, `t_opt`, `t_star`). Each splits the trace the way its counterpart
splits the string. Forgetting the trace gives back the `grammar.rs` language; a later proof
states this for each production below.

Productions [67], [10], [41], [40], [44], [43] and [39] are transcribed as traced grammars
(`reference_t` … `element_t`, by nesting depth as in decision 0004), with four emitters: plain
text, a `CharRef`, an `EntityRef` in content, and one in an attribute value. Two instances:

- **References** (`element_refs`, `rt_refs`): plain text and character references emit
  nothing; an entity reference emits `(in_att, Name)`, its context and name.
- **Expansion** (`exp_at`, `doc_expansion`): plain text emits itself, a character reference its
  character, and an entity reference its expansion.

### Replacement text (§4.5)

`replacement_text(v, r)`: `r` is the [9] `EntityValue` `v` between its quotes, item by item: a
character stands for itself, a `CharRef` for its character (§4.4.5, Included in Literal), an
`EntityRef` for itself (§4.4.7, Bypassed). A `PEReference` has no replacement: WFC PEs in
Internal Subset forbids it in the internal subset. `rt_of(x, n, r)` holds when the binding
declaration of `n` in `x` (§4.2, decision 0005's `ge_binds`) is internal with replacement text
`r`.

### Contexts and the reference graph

A replacement text is read in the context of its reference. In content it must match [43]
`content` (§4.3.2). In an attribute value it is processed in place (§3.3.3, §4.4.5), so it must
be text that [10] `AttValue` allows between its quotes, quotes included (`att_text_t`). The
references inside it inherit that context, except that references in the attribute values of
elements inside a content replacement text are in attribute context.

`ref_edge(x, a, n, b, m)`: the reference `(b, m)` is in the replacement text of `n` read in
context `a`. `ref_path` is a path of `k ≥ 1` edges. `reachable(s, x, a, n)`: `(a, n)` is in the
document element of `s`, or reached from a reference there.

### Constraints and rule IDs

Each applies to the entities `reachable` from the document element. §4.3.2: "Only parsed
entities that are referenced directly or indirectly within the document are required to be
well-formed." Legal Character in entity values is the exception: it applies to every
entity value of the internal subset, referenced or not (ledger 0011).

| Predicate | Text | Rule ID |
|---|---|---|
| `wfc_no_recursion` | §4.1 WFC No Recursion: no reachable entity has a path back to itself, in either context | `WFC-NO-RECURSION` (new) |
| `entities_legal_characters` | §4.1 WFC Legal Character, on the character references in the entity values of the internal subset (ledger 0010; added with step 3, PR 2a; every entity value, not only reachable ones, since ledger 0011) | `WFC-LEGAL-CHARACTER` (existing) |
| `entities_content` | §4.3.2: the replacement text of an internal entity referenced in content matches [43] `content` | `P-43-CONTENT` (new) |
| `entities_att_no_lt` | §3.1 WFC No < in Attribute Values, for indirect references too | `WFC-NO-LT-IN-ATTRIBUTE-VALUES` (existing) |
| `entities_att_text` | §3.3.3, §4.4.5: the replacement text of an entity referenced in an attribute value is text `AttValue` allows | `P-10-ATTVALUE` (new) |

The three new IDs are appended to `Rule`; no existing definition changes.

### Expansion (§4.4)

`exp_with(x, inner)`: a reference to an internal entity expands to its replacement text with
each reference in it expanded (by `inner`), read in its context. A predefined entity the subset
does not declare expands to its character (§4.6). **Any other reference stays as it is**:
external and unparsed entities are not read in v1, and an undeclared name is allowed only where
WFC Entity Declared does not apply (decision 0005). The other rules reject these where the W3C
text does. `exp_at(x, f)` nests `exp_with` `f` deep. `doc_expansion(s, e)`: `e` is `s` with
each reference in its document element expanded.

### Measures and the outcome

A measure is `(depth, count, size)` (`measure_with`, `measure_at`, `measures_of`,
`doc_measures`). Expanding a reference to an internal entity with replacement text `r` adds one
level of depth and one to the count, and copies `|r|` characters, plus the measures of the
references in `r`. A list of references takes the deepest depth and sums the rest
(`combine_measures` over one measure per reference, ledger 0012). Other
references measure `(0, 0, 0)`. Counting copied replacement text, rather than the length of the
result, makes `size` a measure of work, and is what bounds the result (T4a part 1).

`spec_expansion_result(s, b)` returns, in this order: `NotWellFormed(P-1-DOCUMENT)`,
`NotWellFormed` for the constraints above in the order of the table, then
`ResourceLimit` for depth, count and size, then `WithinBudget`. It is a new
`ExpansionResult`, not yet `Outcome`: the outcome of a whole document, with every rule and the
tree, comes with tree construction (plan §4 steps 5 to 7). That outcome will check every rule
before the budget, by decision 2.

## T4a, for review

`t4a_statement()` in `formats/xml/spec/src/expansion.rs`. For every document `s` and budget `b`:

1. **Within budget, the expansion exists and is bounded.** If the result is `WithinBudget`,
   some `doc_expansion(s, e)` exists, every one has `|e| ≤ |s| + max_size`, and every measure
   is within the budget.
2. **No false alarms.** If the result is `ResourceLimit(l)`, the expansion exists, the document
   has no recursion and every replacement text is well-formed where it is used, and its
   measure for `l` exceeds the budget.
3. **Monotone.** If the result is `WithinBudget`, it stays so under any budget at least as
   large in all three limits.

Part 1's length bound is the substantive one: each expansion is at most as long as the
replacement text it copies, so `|e| ≤ |s| + size`. With part 2, the budget rejects exactly the
documents whose expansion exceeds it: a billion-laughs document returns `ResourceLimit` under
any budget smaller than its expansion.

**T4b** (Phase 3): for every input and budget, the parser's work is at most a function of the
input length and the budget. It is stated with the parser, against this budget.

## Not covered here, and where it goes

- The indirect references of WFC Entity Declared, Parsed Entity and No External Entity
  References: step 3, PR 4 (done in PRs 4a and 4b, ledger 0013).
- Default budget values: with the checkers (PR 2), chosen so that the W3C suite's
  well-formed documents are within budget and recorded with their reasons.
- Attribute-value normalization (§3.3.3) and the tree: plan §4 steps 5 to 7. The expansion
  here replaces references only.
- Parameter-entity replacement text and WFC In DTD: step 4 of decision 0005.

## Points to check in review

- `rt_item` against §4.5 and §4.4.5/§4.4.7, and `att_text_char` against §3.3.3 and §4.4.5.
- The traced productions against [67], [10], [41], [40], [44], [43], [39], symbol for symbol.
- Recursion counted across contexts (`b` free in `wfc_no_recursion`), and only for reachable
  entities, per §4.3.2.
- The order of the outcome, and that `size` counts copied replacement text.
- Unexpanded references (external, unparsed, undeclared) measuring `(0, 0, 0)`.
- The T4a statement: these three parts, and the split from T4b.

## Follow-up: the executable replacement text (step 3, PR 2a)

`replacement_text_of` (`formats/xml/spec/src/interp/expansion.rs`) computes the replacement text of an
entity value with a scanner, `rt_scan`, and is proven to give the only one: `forall r,
replacement_text(v, r) <==> res == Some(r)`. Each piece is determined by its first character
(`lemma_rt_piece`): a character other than `&` stands alone, and a reference ends at its first
`;` (`ref_shape`), a `CharRef` never being an `EntityRef` (`lemma_char_ref_not_entity_ref`).
`lemma_t_star_append` and `lemma_t_star_first` (`interp/traced.rs`) are the traced
counterparts of the star lemmas of the matcher.

Writing it found [ledger 0010](../ledger/0010.md): `rt_item` emitted `char_ref_value(s) as
u32`, which Verus leaves unspecified for values from 2^32, so a character reference in an
entity value now has a replacement only if it satisfies WFC Legal Character.

The rest of the checkers follow in further PRs: the references of a string (which needs the
traces of the content grammar to be unique), the reference graph and the constraints, and the
measures with the default budget.

**Evidence:** 4 mutations caught: `%` taken as an entity-value character, a character reference
emitting `&`, a reference taken to end at `>`, and surrogates taken as legal characters.
`formats/xml/spec/tests/expansion.rs` covers characters, quotes, decimal, hexadecimal and zero-padded
character references, `&#38;#60;`, bypassed entity references, and the values without a
replacement text.

## Follow-up: the references of a string (step 3, PR 2b)

`formats/xml/spec/src/interp/refscan.rs` computes the trace of `element_refs` and `rt_refs`, and proves it
unique. A machine reads the string left to right (`scan`, with states for content, tags,
attribute values, comments, PIs, CDATA sections and a reference being read) and emits a
reference when an `EntityRef`'s `;` is read. The proof is compositional:

- `scan` is a fold, so running over `a + b` is running over `a` then `b`
  (`lemma_scan_concat`).
- `tcons(tr, q1, q2)`: every trace of a string in the traced grammar `tr` is the machine's
  output from `q1`, ending in `q2`. `t_cat`, `t_alt`, `t_opt` and `t_star` keep it
  (`lemma_tcons_*`), and each leaf has it from the right state (`lemma_lcons_*`). Comments,
  PIs and CDATA sections take the machine back to content because their content cannot hold
  their end delimiter (`lemma_scan_pi_content`, `lemma_scan_cdata`).
- `tagree(tr, l)`: `tr` has a trace exactly for the strings of `l`, the same production
  without the trace. The combinators keep it too, and by nesting depth the traced [39]
  matches `element_at(d)` at each `d` (`lemma_tagree_element_at`). For [43] `content`, decision
  0004's `lemma_fix_in_input` bounds the depth by the number of `<`.

**Result** (`lemma_refs_scan`): an element, or a replacement text read in content or in an
attribute value, has a trace exactly when it is in the grammar ([39], [43], or `att_text`), and
then exactly one, the machine's. `element_refs_of` and `rt_refs_of` return it, with `ensures`
in both directions.

**Evidence:** 4 mutations caught: a quote that does not open an attribute value, a comment
ending at `->`, character references emitting, and a CDATA section ending at `]>`.
`formats/xml/spec/tests/expansion.rs` covers references in attribute values and content, references in
CDATA sections, comments and PIs that are not references, character references, repeated
references, and strings outside the grammar.

## Follow-up: the replacement texts of a subset (step 3, PR 2c)

`internal_entities_of` (`formats/xml/spec/src/interp/entities.rs`) returns, for an internal subset `x`, a
`(name, replacement text)` pair per binding declaration of an internal entity that has a
replacement text, and is proven
to list exactly the pairs `rt_of` relates: `rt_of(x, n, r) <==> (n, r)` is listed. It reuses
the subset tables of decision 0005 (`binds_here` with `EntityDef` an `EntityValue`), so no
uniqueness of the subset's parse is needed: every binding position is tried.

At a binding position, the value is found by position (`ev_extent`): after the white space
that follows the name, from a quote to the next one (`lemma_ev_shape`: a value cannot hold its
own quote). `lemma_gdd_extent` starts from a `GEDecl` match at that position whose `EntityDef`
is an entity value (`d1`): it proves that value is that substring, and that the same split is
a `GEDecl` with any other `EntityDef` language `d2` that accepts the same substring. It does not
move the substring or describe other matches. Applied to the entity values and to the values
with replacement text `r`, it shows the binding declaration has replacement text `r` exactly
when that value's replacement text is `r` (`replacement_text_of`, PR 2a).

**Evidence:** 3 mutations caught: the value taken to end one character early, the value taken
to start at the name, and every declaration taken as binding. `formats/xml/spec/tests/expansion.rs` covers
the first declaration binding, character references in values, white space around the name,
the other quote inside a value, and declarations without replacement text (external,
illegal character reference, parameter entity, inside a PI or a comment).

## Follow-up: the reference graph and the step-3 constraints (step 3, PR 2d)

The five constraints of this step, as `spec_expansion_result` orders them (No Recursion, Legal
Character, `content`, No `<`, attribute value text), are checked by
`check_expansion_constraints` (`formats/xml/spec/src/interp/entities.rs`), which returns the first one the
document breaks, by its rule, or none. It is proven against the spec definitions as written.

**One split** (`formats/xml/spec/src/interp/refgraph.rs`). For an internal subset `x` and the references
`ns` of a document element (the roots), the references that can occur are numbered: the
roots, and every reference of every replacement text read in content and in an attribute
value (`rt_refs_of`, PR 2b, on the pairs of `internal_entities_of`, PR 2c). `build_graph`
gives each number its successors and is proven to have exactly the spec's edges
(`graph_of`: `ref_edge` holds exactly when the graph has the edge). Paths in the graph are
then exactly the spec's `ref_path`s (`lemma_path`). A worklist search over numbers
(`reach_idx`, proven both ways against paths, terminating because each step marks a new
number) gives the references reached from the roots (`lemma_reach`: exactly `from_roots`,
the inner part of `reachable`). At each reached reference, `node_ok(w, ...)` states
constraint `w` as the spec does at one reference. No Recursion searches again from the
reference's successors and looks for its own name. Legal Character looks the name up among
the names bound to an entity value with an illegal character reference (`illegal_char_names`,
an ends function for `entity_value_illegal_char` with the subset tables of decision 0005).
The other three test each replacement text of the name. `split_first_broken` returns the
first `w` that fails at some reached reference.

**Every split** (`formats/xml/spec/src/interp/entities.rs`). `reachable` is a union over every way the
document splits (`doc_split`). The candidates for `x` are the empty subset and every
`subset_at` position, as for step 2's `search_kind` (`lemma_x_position`: a non-empty subset
with a split is at one). For each, every prolog end with an element after it followed by
`Misc*` is a split (`splits_with`), and the element's references come from the machine
(`element_refs_known`). The first broken constraint of the document is the least over all
splits. `lemma_reach_ok` and `lemma_x_ok` restate each of the five spec constraints as "at
every reference reached in every split", so the per-split results add up to them.

**Evidence:** 9 mutations caught: No `<` checked in content instead of attribute values, the
recursion search started at the reference itself, the search following only the first edge
of each node, attribute-value edges read as content, Legal Character checked against the
wrong names, `Misc*` after the element not checked, one-character subsets skipped, legal
instead of illegal character references, and the last broken constraint reported instead of
the first. `formats/xml/spec/tests/expansion.rs` covers each constraint directly and indirectly, in
content and in attribute values, entities that are declared but not referenced, and the
order of the rules. `formats/xml/oracle/spike/content_diff.py` now applies the five constraints and adds
150 documents whose entities have markup, reference other entities or themselves, or have
illegal character references. libxml2 and expat agree on all of them but two: an entity value
with an illegal character reference that the document does not reference. Both parsers reject
it at the declaration; the spec checks only referenced entities. That is ledger 0011, a
proposed spec fix in its own PR.

`lemma_rt_step` (PR 2a) went over its resource limit with this code present; its per-trace
step is now its own lemma (`lemma_rt_step_trace`), with the same statement.

**Cost.** The candidates and splits are those of step 2. Per split, the graph has one node per
distinct reference in the roots and replacement texts, and No Recursion searches once per
reached reference, so the work is about the number of references times the size of the graph.
That is enough for this step; the measures (PR 2e) and T4a's benchmark (PR 3) will show
whether it needs to be cheaper.

## Follow-up: Legal Character in every entity value (ledger 0011)

`entities_legal_characters` first applied only to the entities the document references, like
the other four constraints. The harness found that libxml2 and expat reject an illegal
character reference in any entity value of the internal subset, and the W3C text agrees (WFC
Legal Character is on [66] wherever it matches). The definition now requires the internal
subset to be in `int_subset_legal_chars`, [28b] with every entity value restricted to legal
character references, built like WFC PEs in Internal Subset. The other four constraints keep
their per-reference scope.

In the checker, constraint 1 no longer goes through the reference graph (`node_ok(1, ...)`
holds everywhere): `x_first_broken` checks each candidate subset with
`is_int_subset_legal_chars` (`ends_int_subset_gen` with `ends_entity_value_legal`), and
`lemma_constraint_x` ties the per-subset results to each spec constraint.

**Evidence:** 4 mutations caught: legal and illegal character references swapped, any entity
value accepted, short subsets not checked, and the legality check inverted. The tests add
unreferenced, non-binding and parameter-entity values, and a declaration inside a comment.
`content_diff.py` no longer disagrees with libxml2 and expat on these documents.

## Follow-up: the measures and the outcome (step 3, PR 2e)

`check_expansion(s, b)` (`formats/xml/spec/src/interp/entities.rs`) is proven equal to
`spec_expansion_result(s, b)`: [1] `document`, the five constraints (PR 2d), then the depth,
count and size limits of the budget.

**Summaries.** The measures are a relation with fuel (`measure_at(x, f)`), and `exceeds` asks
whether some measure, at some fuel, is over a limit. Each node of the reference graph (PR 2d)
gets a summary of that relation at one fuel: whether it relates the node to any measure, and
per component the largest value, capped at the limit plus one (`summ_ok`,
`formats/xml/spec/src/interp/measure.rs`). Capping keeps the numbers small (a billion laughs is decided at
once) and loses nothing, since only "over the limit" matters.

**Rounds.** `round_spec` computes the summaries for one more unit of fuel from those of the
last: per name, the largest over its replacement texts of their references' combined summary,
shifted by one level, one expansion and the text's length (`lemma_node_next`, from
`lemma_seq_summ` for a list and `lemma_shift`, `lemma_either` for the choices). Only nodes
reached from the roots are summarized, and their references are reached too
(`lemma_ix_closed`), so a recursive entity the document never references does not matter.
Measures only grow with fuel (`lemma_measure_at_mono`), so summaries only grow, and they are
bounded by the caps: the rounds stop, by a potential (`pot_sum`), when one changes nothing.
From then on every round gives the same summaries (`lemma_fixpoint`), so those are the
summaries of every larger fuel, and a split's roots exceed a limit exactly when their combined
summary does (`lemma_split_exceeds`). The splits and candidate subsets are those of PR 2d.

This needed `measures_of` in a form Verus can establish (ledger 0012, its own PR).

**Evidence:** 6 mutations caught: one extra character in the size, the shallower depth taken,
a limit reached counted as over, the rounds stopped after one, an empty list given no measure,
and the size limit ignored for non-empty subsets. `formats/xml/spec/tests/expansion.rs` checks a small
entity tree at and just under each limit, references in attribute values, predefined and
character references, an unreferenced entity, the order of the limits, a billion laughs (nine
levels of ten) against four budgets, and the earlier outcomes.

## Follow-up: the default budget (step 3, PR 2f)

`DEFAULT_BUDGET` (`formats/xml/spec/src/expansion.rs`) is depth 64, 100,000 expansions and 10,000,000
characters of copied replacement text. The values come from the W3C suite, as planned above.

`formats/xml/oracle/spike/budget_survey.py` runs every XML 1.0 test the suite expects to be well-formed
(`valid` and `invalid`, 855 tests) through `check_expansion` with an unlimited budget
(`formats/xml/oracle/examples/expansion_measures.rs`). For each, it finds the smallest limit of each kind
the document fits within. All 852 that the checker can take are within budget, none is
rejected by a step-3 constraint, and the largest measures are depth 2 (`not-sa04`), 14
expansions and 192 characters (`ibm-valid-P10-ibm10v07.xml`). The other three are the
Japanese translations of the Recommendation (`pr-xml-*`, over 200 KB), too large for the
checker's quadratic element table. They are the suite's heaviest real use of entities: a plain
script (not verified) gives depth 2, 1,182 expansions and 4,634 characters.

The defaults leave a wide margin over that (32 times the depth, about 85 times the count,
about 2,000 times the size) and stop a billion laughs, which needs over a billion expansions.
The survey also checks every document against `DEFAULT_BUDGET` and fails if one is over it.

The same PR carries two speed-ups from the review of PR 2e: `check_expansion` passes its
element table to the constraint search (`first_broken_with`) instead of building a second
one, and `x_limits` builds no entity tables for a subset with no split.

## Follow-up: T4a, the parts that follow from the outcome (step 3, PR 3a)

`formats/xml/spec/src/interp/t4a.rs` proves the parts of `t4a_statement` that follow from
`spec_expansion_result` and the definitions, without the expansion:

- `lemma_t4a_measures`: within budget, every measure of the document is within the budget
  (part 1, its last clause).
- `lemma_t4a_limit`: `ResourceLimit(l)` only for a document that is [1] `document` and meets
  the five constraints, and whose measure for `l` exceeds the budget (part 2, without the
  expansion's existence).
- `lemma_t4a_monotone`: a larger budget keeps a document within budget (part 3, whole).

Still to prove: that a document within budget, or over it, has an expansion
(`doc_expansion`), and that every expansion is at most `|s| + max_size` long. That relates the
expansion traces (`exp_at`) to the reference traces and measures (`measure_at`) of the same
replacement texts, and is the next step, with the billion-laughs benchmark.

**Evidence:** 2 mutations caught: a smaller size budget accepted as larger, and the size
measure bounded by the depth limit.

## Follow-up: the billion-laughs benchmark (step 3, PR 3b)

`formats/xml/oracle/examples/billion_laughs.rs` runs entity-expansion attacks through the verified
`check_expansion` with `DEFAULT_BUDGET`, and asserts that each returns `ResourceLimit`. The
families are nested laughs (up to 200 levels, or width 100), quadratic blowup nested once, and
a doubling chain of 80 entities. Their expansions reach 10^10 characters. On the session's
container (release build), each is decided in 0.05 to 10 seconds; the time follows the input's
length, about quadratically, and not the expansion:

| Input | Characters | Outcome | Time | Same length, no entities |
|---|---|---|---|---|
| laughs 10×10 | 539 | count | 63 ms | 31 ms |
| laughs 200×2 | 5,489 | depth | 4.3 s | 2.4 s |
| quadratic 2000×3 | 8,059 | size | 9.2 s | 5.1 s |
| chain 80 | 2,069 | depth | 0.7 s | 0.35 s |

A document without entities of the same length, timed beside each attack, takes about half
as long. The rest is the entity checks' own tables (candidate subsets, a second element table
per split), not the expansion. The quadratic cost is the reference checker's grammar tables
(an end set per start position), shared by every checker since step 1. The reference checker
is a proof device, not the parser: T4b (Phase 3) bounds the parser's work, and plan §6
compares the parser's speed with libxml2. So the rows-per-node change suggested on PR 2e is not made: the fixpoint is not
where the time goes.

## Follow-up: T4a proven (step 3, PR 3c)

`interp::t4a::lemma_t4a` proves `t4a_statement()`. The new parts are the expansion's length
bound and its existence; the rest is PR 3a's lemmas.

- **Simulation** (`interp/simtrace.rs`): two instances of a traced grammar of `expansion.rs`
  that differ only in their emitters simulate each other: a trace of one gives a trace of the
  other, related by `r`, when `r` is closed under concatenation and the leaves simulate. One
  lemma per traced production, generic in the emitters, as `refscan.rs` does for one pair.
- **Length** (`lemma_doc_expansion_bound`): an expansion at fuel `f` gives, by the same parse,
  the references of the element, each with a measure at fuel `f`, and is at most the element
  plus their size: text is copied, a character reference becomes one character, and `&n;`
  becomes at most `|&n;|` plus its size (induction on `f`, `lemma_exp_bounded`). Those
  measures are a `doc_measures` of the document, so within budget `|e| <= |s| + max_size`.
- **Existence** (`lemma_doc_expansion_exists`): a reference expands at some fuel when every
  reference in its replacement text does (`lemma_good_from_refs`, using `P-43-CONTENT` or
  `P-10-ATTVALUE` for the replacement text's references and monotonicity in the fuel). A
  reachable reference that does not expand has such a child, so it starts a path of them of
  any length; No Recursion makes their names distinct, and each name is a substring of the
  internal subset `x`, so a path longer than `(|x| + 1)^2` is impossible (pigeonhole over the
  substrings' positions). The document's split into prolog, element and `Misc*` with its
  internal subset exists for every [1] `document` (`lemma_doc_split_exists`).

No `assume`, `admit` or `external_body`. No spec definition changed; two doc comments in
`expansion.rs` now point to `lemma_t4a` instead of "a later step".

**Evidence:** 3 mutations caught: No Recursion dropped from the assumptions, the length bound
one character tighter, and the fuel-monotonicity step removed. All new lemmas also verify
with 40% of the default resource limit.

## Follow-up: the rules of steps 1 and 2 on indirect references (step 3, PR 4a)

Decision 0005 checked Entity Declared, Parsed Entity and No External Entity References on the
document element's own references. `expansion.rs` now states them for every reference the
document reaches through replacement texts, with the same rule IDs (new items; no existing
definition changes):

- `entities_declared`: every reference reached in a split whose prolog is
  `prolog_declaring(x)` (`reachable_declaring`) names a predefined entity or one `x`
  declares (`declared_names`). Where decision 0005 exempts the document (an external subset
  or a parameter-entity reference, without `standalone='yes'`), nothing is required. A
  declaration later in the subset counts: an entity value's references are read when the
  entity is used (§4.4.7, Bypassed).
- `entities_parsed`: no reference reached names an unparsed entity.
- `entities_att_no_external`: no reference reached in an attribute value names an external
  entity (§3.1: "direct or indirect").

They were not part of `spec_expansion_result` at first: adding them changes that definition,
so it is its own PR (4b) with a ledger entry, as AGENTS.md asks.

**Checker:** constraints 5 to 7 of the step-3 search (`interp::refgraph::node_ok`), checked per
reference from lists of the names `x` declares, binds to an unparsed entity and binds to an
external one (`refgraph::Lists`). Entity Declared is checked only in the splits whose prolog
is `prolog_declaring(x)` (`split_ok_where`). `expansion_first_broken` takes the first
constraint to look at, so `check_expansion_constraints` (0 to 4) is unchanged and
`check_entity_refs` decides 5 to 7.

**Evidence:** 3 mutations caught: No External Entity References checked in content too, the
prolog condition of Entity Declared dropped, and predefined names not counted as declared.
`formats/xml/oracle/spike/content_diff.py` adds 61 documents with undeclared, unparsed and external
entities reached through one or two replacement texts, in content and attribute values, under
declaring and exempt prologs: 46,913 documents, 2 disagreements, both the expat behaviour of
ledger 0008 already listed.

## Follow-up: the outcome checks them (step 3, PR 4b, ledger 0013)

`spec_expansion_result` now checks `entities_declared`, `entities_parsed` and
`entities_att_no_external` after the five step-3 constraints and before the budget, naming
`WFC-ENTITY-DECLARED`, `WFC-PARSED-ENTITY` and `WFC-NO-EXTERNAL-ENTITY-REFERENCES`
([ledger 0013](../ledger/0013.md)). The expansion still leaves a reference to an
undeclared, external or unparsed entity as it is, but within budget that now happens only where
the rules allow it: undeclared names where Entity Declared does not apply, and external entities
in content. `check_expansion` follows (constraints 5 to 7 of `first_broken_with`), and T4a's
statement and proof are unchanged: its parts depend only on the five step-3 constraints and the
outcome's shape.
