# 0019: Bind's cost, and the T4b term for it

- **Status:** Accepted (#163; accepted 2026-12-12). The amended `work_bound`, with `bind_work`
  and the declaration tree's sums, is in `formats/xml/parser/src/theorems.rs` (the PR after #163) and frozen
  with the rest of T4b.
- **Date:** 2026-12-12
- **Plan step:** Phase 3, decision 0018 step 5 (Bind). This record settles the open problem that
  decision 0018, section 1, left for this step. It amends T4b (decision 0017), whose statement is
  frozen, so it needs this record.

## Context

Bind computes, before Check A, the bindings and the outcome of the DTD as read without the budget
(`params::dtd_text`). The four entity WFCs of Check A look names up there, and the spec reports
them before any limit, so Bind cannot use the budget (decision 0018, section 1).

Decision 0018 gave two plans:

- first, look for an `N log N` reading;
- failing that, use the cached reading, with its `(m + 2) · S` bound, and amend T4b by a decision
  record.

This record reports the search and amends T4b. It also corrects one assumption of decision 0018:
`S`, the size of the internal subset plus the replacement texts read, is not bounded by the
input's length.

## What the search found

**1. Documents without `standalone='yes'` need no re-reading.** In `params::read_item`, a
reference that is not read sets the cutoff flag `cut` when the document is not standalone. After
that, every entity and attribute-list declaration reads as nothing, parameter-entity declarations
included (`entity_or_attlist_decl` covers [70] `EntityDecl`). So the set of declared parameter
entities stops growing at the first unread reference. Before that reference, every reference has
resolved.

Re-reading an entity whose earlier reading succeeded with every reference resolved gives the same
reading:

- the binding of a name is its first declaration, and the declarations read so far only grow at
  the end;
- by the recursion argument of decision 0018, section 1, the re-reading cannot fail where the
  first did not.

The re-reading therefore binds nothing new and leaves `cut` as it found it. After the cutoff, the
state is frozen. So without `standalone='yes'`, each parameter entity is read at most twice: once
before the cutoff and once after it. Bind's work is then linear in `S`.

**2. With `standalone='yes'`, re-reading is needed, and `N log N` is not in reach.** In a
standalone document, `cut` stays false. A reference inside a replacement text to a parameter
entity not yet declared reads as nothing; call it a *hole*. A later inclusion, after the name is
declared, must read it. Decision 0018's two examples show this, through any depth of references
that resolved before.

Each hole is filled at most once, so the work that produces new bindings is linear. The cost lies
in finding, at an inclusion, the holes beneath the included entity whose names were declared
since. Take a chain of entities, each written with character references as decision 0018's
examples are:

```text
C1 = "%C2; %n1;"   C2 = "%C3; %n2;"   ...   Ck = "%nk;"
```

and a subset that declares `n1`, includes `%C1;`, declares `n2`, includes `%C1;`, and so on. The
`i`-th inclusion must reach the hole in `Ci`, `i` levels down. A per-entity index of its own holes
does not help, because the hole is in a descendant. An index of every descendant's holes is
quadratic in space.

The references form a directed acyclic graph that gains edges as names are declared. A
parameter entity is shared by every entity that references it, so per-tree techniques (Euler
intervals, merging smaller sets into larger) do not apply. What remains is reachability under edge
insertion in a DAG, and no `N log N` method is known for it. This is evidence, not a lower-bound
proof, so the question stays open for later work.

**3. `S` can exceed the input's length.** A parameter-entity declaration inside a replacement text
declares an entity whose replacement text is read in turn. With one more layer of character
references at each level, the nesting can be `k` deep in about `2k²` characters of input:

```text
<!ENTITY % A '<!ENTITY &#37; B "<!ENTITY &#38;#37; C &#39;...&#39;> &#38;#37;C;"> &#37;B;'> %A;
```

Each level's replacement text holds the rest of the chain, so the texts read add up to about `k³`
characters, `n^1.5` in the input's length `n`. The spec's checker accepts the three-level form of
this chain, with a general entity declared at the innermost level and referenced in the document
element (checked while preparing this record). Bind must recognize each of these texts, because
each is a different text, so its work is at least `S` in this form.

## Decision

### 1. Bind is the cached reading

Bind reads the internal subset as `params::read_text` does, with a cache per parameter entity.

- **Without `standalone='yes'`:** a reading that succeeded with every reference resolved is
  reused in any later state. A reading after the cutoff is reused for the rest of the subset.
- **With `standalone='yes'`:** a successful reading is reused while the set of declared
  parameter entities is unchanged, as in decision 0018. A reading without holes is reused in any
  state.

Two checks run on every reference, before the cache is consulted:

- Entity Declared for a reference at the top level of a standalone document;
- No Recursion against the stack.

A failed reading is never reused, since the first failure ends the reading. Bind's proof that it
gives `dtd_text`'s bindings and outcome goes to `formats/xml/spec/src/interp/`, with no spec change.

### 2. The amended T4b

`work_bound` gains a term for Bind:

```text
work_bound(x, b, out) = WORK_C · N · (lg N + 1)          // as before (decision 0017)
                      + WORK_C · bind_work(x) · (lg N + 1)
```

`N` is as before. The term `bind_work(x)` is defined from the decoded text, with its line ends
normalized, and its internal subset `x0` (`outcome::subset_of`). It is 0 when decoding fails or
the text is not a document. Its parts:

- The **declaration tree** has `x0` at its root. For each internal parameter-entity declaration
  ([72] `PEDecl` with an [9] `EntityValue`) that occurs in a node's text, the node has a child
  whose text is that declaration's replacement text. Every declaration counts, not only the
  binding one. This makes the tree a fact about the texts alone, independent of the reading's
  order and of its failures. It is finite, because a replacement text is shorter than the
  declaration that holds it.
- `S(x)` is the sum of the lengths of the tree's texts.
- `m(x)` is the number of its nodes.
- `R(x)` is the sum of the lengths of the non-root nodes' texts that have a [69] `PEReference`
  among their items (a `%` in a comment, a processing instruction or a literal does not count). Only these replacement texts can have a hole beneath them. A replacement text
  without a reference has no hole, and neither does one whose references all lead to texts
  without holes, so Bind reuses their readings in any state (section 1).
- `bind_work(x)` is `2 · S(x) + (m(x) + 2) · R(x)` when the document is `standalone='yes'`, and
  `2 · S(x)` otherwise.

The `lg N` factor leaves room for the sorted name tables, as in decision 0017. The term covers:

- reading each node's text twice, and each text counted in `R` at most `m + 2` times more (a
  reused reading costs one step at its reference, within the text that holds the reference);
- computing each replacement text from its literal (at most the literal's length);
- the lookups.

### 3. What the term means

- For a document without parameter-entity declarations in its replacement texts, `S` is at most
  twice the internal subset's length. If, in addition, its replacement texts contain no
  parameter-entity references, `R` is 0, and the bound stays `N log N` in the input whether or not
  the document is standalone. This covers a flat DTD with many parameter entities that are
  declared and never used, or used only at the top level (found in review: the first draft's
  `(m + 2) · S` was quadratic there).
- Without `standalone='yes'`, the bound is linear in `S`, which is at most quadratic in the
  internal subset's length, and only that large for the nested escaping above.
- With `standalone='yes'` and references inside replacement texts, the extra work is at most
  `(m + 2) · R`. A hostile internal subset with forward references inside replacement texts can
  force about that much. Real DTDs do not have that shape. The parser's documentation will state
  the term.
- T7 stays exact. Bind is never cut short by the budget, because the spec reports the entity WFCs
  before any limit.

The definition of `bind_work` lands in `formats/xml/parser/src/theorems.rs` with the first Bind PR, together
with the amended `work_bound`. It is reviewed against this record, then frozen like the rest of
T4b. `WORK_C` keeps the one-time amendment of decision 0017.

## Alternatives considered

- **Keep looking for `N log N` before building Bind.** Point 2 above reduces it to an open problem
  in dynamic graph reachability. The rest of step 5 and steps 6 and 7 wait on Bind, and the term
  can be tightened later by a new record if an `N log N` method appears.
- **A spec change that makes undeclared parameter-entity references inside replacement texts a
  rejection.** It would make Bind linear in `S`. But the spec would then reject documents that
  XML 1.0 and the reference parsers accept. The rule is no spec changes except for bugs, and this
  is a cost problem, not a bug (decision 0018 keeps it as the last resort).
- **A cruder term, such as `n²` for every document.** It is simpler to state, but it would weaken
  T4b for every input, including the large documents without a DTD that the `N log N` shape
  exists for.
- **Count only the binding declarations.** It is tighter, but which declaration binds depends on
  the reading's order and on where the reading fails, so the term would depend on the reading
  itself. Counting every declaration overestimates only the work on duplicate declarations.

## Consequences

- Decision 0017's T4b statement changes in one place, `work_bound`. T5, T6, T7 and the entry
  point's signature are unchanged.
- Step 5 proceeds in this order:
  1. Bind, with the `interp/` lemma that it gives `dtd_text`'s bindings and outcome;
  2. the four entity WFCs over the skeleton and the bindings;
  3. the budgeted reading and expansion.
- The `N log N` question for standalone documents stays open. A later record may tighten the
  term.
