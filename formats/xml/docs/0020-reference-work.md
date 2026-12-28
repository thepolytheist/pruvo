# 0020: The reference graph's two costly checks, and the T4b term for them

- **Status:** Proposed. The user chose to amend T4b on 2026-12-15. They chose it over searching for
  an `N log N` algorithm first, and over building only the document element's part first. On the
  same day they chose to fold No Recursion across contexts (section 2 of the findings) into this
  record. The amended `work_bound` lands in `formats/xml/parser/src/theorems.rs` with the first PR that makes
  either check, and is frozen with the rest of T4b.
- **Date:** 2026-12-15
- **Plan step:** Phase 3, decision 0018 step 5 (expansion). It amends T4b (decision 0017, amended
  by decision 0019), whose statement is frozen, so it needs this record.

## Context

After the budgeted reading of the internal subset succeeds (`dtdb.rs`), `spec_expansion_result`
checks eight constraints on the entity references the document reaches. Then it checks the
document's measures against the budget.

A reference is a pair `(a, n)`: a context `a`, in content or in an attribute value, and an entity
name `n`. It leads to the references of `n`'s replacement text, read in that context
(`expansion::ref_edge`, `rt_refs`). The references reached have two kinds of roots:

- **The document element's references.** They are read against the whole DTD as read.
- **The references in the default values of each [52] `AttlistDecl`** (decision 0009). Each one
  is read against the DTD as read *before* that declaration, its prefix `y` (`dtd_roots`,
  `default_reachable`). Entity Declared reads them against the internal subset's own declarations
  before it (`default_reachable_declaring`).

The spec's checker builds a reference graph for each default-value root from that root's prefix,
and it searches the graph once per reference reached for No Recursion
(`interp::refgraph::no_recursion_at`). Decision 0009 noted that the first of these is at least
quadratic, and left sharing across roots "for later". The parser needs a bound for both, and T4b's
`work_bound` has no term for them.

## What the search found

### 1. The default values' roots

A general entity, once bound, stays bound to the same declaration, since its first declaration
binds (§4.2). So the graph of a prefix `y` is the graph of the whole DTD as read with one change:
the entities `y` does not bind have no replacement text, and so no edges. Call an entity *active*
at a root when the root's prefix binds it.

- **Six constraints are linear.** For Legal Character, `content`, No `<` in Attribute Values,
  the `AttValue` text, Parsed Entity and No External Entity References, an inactive entity never
  breaks the constraint. An active one breaks it exactly when it does in the whole DTD. So a root
  breaks the constraint when an active path leads from it to an entity that breaks it.
  The parser marks entities in the order they are bound. When an entity becomes active, it is
  marked if it breaks the constraint itself, or if it references an entity already marked. Each
  new mark then propagates back to the active entities that reference the marked one. This gives
  each entity the earliest position from which it reaches a break. That costs one pass over the
  graph, since each entity is marked once and each edge is looked at twice: when its source
  becomes active, and when its target is marked.
- **No Recursion is not.** An entity breaks it at a root when it lies on a cycle of active
  entities. That cycle forms at the position where its last entity is bound. Finding, for each
  entity, the earliest position at which it lies on a cycle is incremental cycle detection under
  node insertion. No simple linear method for that is known.
- **Entity Declared is not either.** At a root, a reference breaks it when its entity is *not yet*
  declared. That holds for an interval of positions, not from some position on, so the marking
  above does not apply.
- **The measures** (`root_measure`, `dflt_measures`) also depend on which entities are active.
  An entity's measure grows as more entities beneath it become active. So one computed value per
  entity cannot serve every root.

### 2. No Recursion across contexts

No Recursion holds at a reached reference `(a, n)` when no path leads from it to `(b, n)`, for
*either* context `b` (`wfc_no_recursion`). A path back to the same pair is a cycle of the graph,
and one depth-first search finds every cycle. A path to the other context is not a cycle. The
entity `e` with replacement text `<x y='&e;'/>` is an example: `(content, e)` leads to
`(attribute, e)`, which is recursion, and the graph has no cycle.

A path in an attribute value never leads back to content, since a replacement text read in an
attribute value has only attribute-value references (`att_text_t`). So the only paths of this
second kind go from `(content, i)` to `(attribute, i)`. Each crosses exactly one *switch*: an edge
from `(content, j)` to `(attribute, k)`, made by a reference in an attribute value of a tag in
`j`'s replacement text.

Deciding whether some reached `(content, i)` leads to `(attribute, i)` is a reachability question
for pairs of nodes. No linear method is known for that in general. What does hold is that only
the entities `j` with a switch matter. For each such `j`:

- one forward search over attribute values, from all of `j`'s switch targets, marks the entities
  `i` whose `(attribute, i)` it reaches;
- one backward search over content, from `(content, j)`, looks for a marked `i` whose
  `(content, i)` the document reaches.

That is two searches per such entity.

These findings are evidence, not lower-bound proofs. The questions stay open for later work, as
decision 0019's does.

## Decision

### 1. The searches

- **For each `AttlistDecl` of the DTD as read whose default values hold a reference,** the parser
  searches the reference graph of its prefix. Active entities have their edges, and inactive ones
  are leaves. Entity Declared uses the graph of the subset's own declarations before the root. The
  six linear constraints may use the marking of section 1 of the findings instead. The measures of
  each root are computed by the same kind of search, after the constraints pass.
- **For No Recursion,** one depth-first search over the graph finds the cycles reached. Then, for
  each entity with a switch, the two searches of section 2 of the findings find the paths that
  change context. They run once, for the document element's references. A default value's
  references are all in an attribute value, so a default-value root reaches only
  attribute-value references and never a switch. For such a root, No Recursion is a cycle within
  its search, and it needs no switch searches.

### 2. The amended T4b

`work_bound` gains a term for the reference graph:

```text
work_bound(x, b, out) = WORK_C · N · (lg N + 1)                // decision 0017
                      + WORK_C · bind_work(x) · (lg N + 1)     // decision 0019
                      + WORK_C · ref_work(x, b) · (lg N + 1)
```

`N` and `bind_work` are as before. `ref_work(x, b)` is defined from the following:

- the decoded text, with its line ends normalized;
- its internal subset `x0` (`outcome::subset_of`);
- its standalone flag `sa` (`params::doc_standalone`).

It is 0 when decoding fails, the text is not a document, or the budgeted reading
`params::dtd_read_b(sa, budget_lim(b), x0)` does not succeed. When that reading succeeds with the
DTD as read `o`:

- `D` is the number of entries of `params::dtd_roots(sa, x0)` whose declaration has at least one
  reference in its default values (`attlist_default_refs` gives a non-empty trace);
- `K` is the number of general entities bound in `o` to an internal entity (`rt_of(o, n, r)`)
  whose replacement text `r`, read in content, holds a reference in an attribute value:
  `rt_refs(false, r, ns)` with some `ns[k].0` true;
- `T` is the size of Bind's tree: the subset and the replacement texts of its parameter entities,
  `tree_sum(x0, true)`, already counted once by `bind_work` (decision 0019);
- `ref_work(x, b)` is `(D + K) · (o.len() + x0.len() + T)`.

One search reads at most the declarations of `o`, and for Entity Declared those of `x0`. The
replacement texts and their references lie within those declarations. A search over the entities
declared before a default value's root works on Bind's table of general entities masked to those
entities, so it also reads the table, whose entries are the general-entity declarations of Bind's
tree: at most `T` (amended after the first part of step 3, see the note below). So one search costs
at most a constant times `o.len() + x0.len() + T`. The `lg N` factor leaves room for the name
lookups.

*Amendment (step 3, the default values' roots).* The record first stated the term as
`(D + K) · (o.len() + x0.len())`. A default value's root reads its references against the DTD as
read before it, so its search runs over Bind's table masked to the entities declared there, and
reading that table costs its length, which `o` and `x0` do not bound: a parameter entity's
replacement text can declare general entities without ever being included. Searching a compact
graph of the entities `o` declares would keep the first term, at the cost of new path lemmas; the
term counts `T` instead, which `bind_work` already holds.

### 3. What the term means

- `D` is 0 for a DTD without references in its default values, and `K` is 0 when no replacement
  text has a reference in an attribute value. Then the bound is unchanged, whatever the DTD's
  size. This covers almost every real DTD. Defaults are usually literal strings, and an entity
  used in attribute values is usually plain text.
- When the budgeted reading succeeds, `o` is at most the following:
  - the internal subset;
  - the replacement text it copied, which the budget's size limit bounds;
  - two spaces per inclusion.

  So the extra work is at most `D + K` times a quantity linear in `x0`, the budget's size, its
  count and the size of Bind's tree.
- A hostile internal subset can force about `(D + K) · o.len()` steps, quadratic in its length. It
  needs many attribute-list declarations whose defaults reference entities, or many entities whose
  replacement texts hold tags with references in their attribute values. Real DTDs do not have
  that shape. The parser's documentation will state the term.
- T7 stays exact. The spec reports the constraints before the measures' limits, so the budget cannot
  cut these searches short.

## Alternatives considered

- **Search for an `N log N` method first** (as decision 0018 did for Bind). The findings reduce
  these checks to the following:
  - incremental cycle detection;
  - pairwise reachability;
  - non-monotone questions over prefixes.

  That search would hold up the rest of expansion. A later record can tighten the term if a method
  appears.
- **Check only the document element's references now, and leave the default values for later.**
  It defers the same question. Until it is settled, the parser would not decide
  `spec_expansion_result`.
- **A separate record for No Recursion across contexts.** Both terms come from the same graph and
  have the same shape, so one record states them together.
- **A spec change.** Examples would be reading default values against the whole DTD as read, or
  counting recursion only within one context. §4.1 requires a general entity's declaration to
  precede any reference in a default value (decision 0009). §4.1's No Recursion concerns the
  entity, not the context where it is referenced. The rule is no spec changes except for bugs.
- **A cruder term, such as `n²` for every document.** It would weaken T4b for every input,
  including the large documents without a DTD that the `N log N` shape exists for.

## Consequences

- Decision 0017's T4b statement changes in one place, `work_bound`, which gains a third term. T5,
  T6, T7 and the entry point's signature are unchanged.
- `ref_work` and the amended `work_bound` are defined in `formats/xml/parser/src/theorems.rs` with the first
  PR that makes either check. They are reviewed against this record, then frozen.
- Step 5 continues in this order:
  1. the reference graph;
  2. the constraints from the document element's references;
  3. the default values' roots;
  4. the measures against the budget.
