# 0015: Ends with a bounded window

- **Status:** Accepted (#128). Step 1 (`interp/wends.rs`): #129. Step 2, first part (`attlist` and the shared leaves): #130. Second part (the content-particle tables, `NCName` and `QName`): #131. Third part (the declaration leaves, the `element_decl` and `dtd` generics, and `params`): #132. Fourth part (the element tables of `element.rs`): #133. Step 3, first part (`entities.rs`): #137. Second part (`nsnames`, `namespaces`, `names`, `docmodel`): #138. Third part (`expansion`, `normalize`, `defaults`, `attrs`, `tags`, `refscan`, `common`, `prolog`, `document`): #139. Fourth part (the DTD modules and the element tables): #140. The dense matcher is removed: #141.
- **Date:** 2026-12-08
- **Plan step:** Phase 2 (plan §5.2): mutation fuzzing needs a checker fast enough to run the
  W3C suite's documents as seeds. Follows decisions 0003 (the generic matcher) and 0004 (its
  tables), and their performance follow-ups.

## Context

The checkers decide productions with a generic matcher (decision 0003, follow-up on the generic
matcher). An ends function returns, for a start position `k` in the input `s`, a `Vec<bool>` of
length `s.len() + 1`: entry `j` says whether `s[k..j]` is in the language (`is_ends`). The
combinators (`ends_cat`, `ends_alt`, `ends_star`, ...) build their result from their operands'
vectors.

Every result has the length of the whole input, whatever its content. A literal such as
`<!ATTLIST` tried at a position where the input does not start with it allocates and scans
`n + 1` entries to return nothing. A concatenation scans its first operand's `n + 1` entries for
ends, then builds another. So every node of a production, at every position the matcher tries,
costs `O(n)` even when it matches a few characters or none. Productions tried at every position
of a large internal subset or document then cost `O(n²)` times the number of nodes.

Mutation fuzzing (#125) found W3C documents the checker took minutes on. Two targeted fixes
removed the worst repetitions: windowed content-particle tables (#126) and reading the DTD once
for attribute lookups, with `PrefixedName` in one pass (#127). Eleven seeds still take over a
second (1 to 24 s), and the W3C suite run takes 3 min 22 s. Profiles of what remains
(`ibm05v04.xml`, 7,755 bytes, 24 s) show no single hot spot: the time is spread over generic
`ends_cat`, `ends_alt` and `ends_star` nodes of the `AttlistDecl`, markup-declaration, content
and entity-expansion productions, across the checkers that read the DTD and the tree, and
`calloc` of full-length vectors alone is 18%. This is the representation's own cost.

## Decision

1. **A bounded window.** An ends result becomes a struct:

   ```rust
   pub struct Ends { n: usize, lo: usize, bits: Vec<bool> }
   ```

   Entry `j` is `bits[j - lo]` for `lo <= j < lo + bits.len()`, and `false` everywhere else.
   Its view is the same dense sequence as today: `Seq::new(n + 1, |j| lo <= j < lo + bits.len()
   && bits[j - lo])`, with `lo + bits.len() <= n + 1`. A result with no ends has an empty
   window and costs nothing to build.

2. **Contracts unchanged.** Because `r@` is still the dense `Seq<bool>` of length
   `s.len() + 1`, every `ensures is_ends(s@, k, L, r@)` keeps its text and meaning, and so
   does every theorem about a checker. What changes is the type in signatures (`Vec<bool>`
   becomes `Ends`, `Vec<Vec<bool>>` becomes `Vec<Ends>`) and the code that builds or reads
   vectors by hand (`no_ends` with `set`, indexing), which uses `Ends` methods with contracts
   in terms of the view: `empty(n)`, `get(j)`, `set(j, b)`, `or_into`, `from_dense`.

3. **Combinators work on windows.** A literal at a position where it does not match returns
   the empty window; where it does, a window of one entry. A concatenation visits only its
   first operand's window and merges the windows of the second operand's results. Alternation
   merges two windows; star and plus grow theirs from the ends they reach. Each node then costs
   the size of the windows it touches, a few characters for names, literals and white space,
   rather than the length of the input. The linear leaves (`ends_star_class`,
   `ends_whole_from`, ...) and the tables of decision 0004 (built window by window between
   `>`s) keep their structure.

4. **Migration in steps, each verified and measured.**

   1. `Ends` with its view, invariant and methods, and the combinators of `interp/ends.rs`
      over `Ends`, with conversions from and to the dense form. No other checker changes yet.
   2. The checkers move to `Ends` module by module, starting with those the profile names:
      `attlist`, `dtd` and `params` (the DTD as read), then `element`, `entities`, `expansion`,
      `nsnames`, the tables of `element_decl`. Where a migrated checker meets one not yet
      migrated, a conversion (`O(n)`) joins them; it disappears when both sides are migrated.
   3. The dense `Vec<bool>` form is removed once nothing uses it.

   Each step keeps `cargo verus verify --workspace` green, is mutation-checked like any proof,
   and is measured on the eleven slow seeds and the W3C suite run, whose output must stay the
   same.

## Alternatives considered

- **A list of end positions** (`Vec<usize>`). Smaller still for sparse results, but it changes
  the view: every `is_ends` contract and every proof that reads `r@[j]` would be rewritten.
  The bounded window keeps them as they are.
- **More targeted fixes**, as in #126 and #127. Each removes one repetition, but the remaining
  cost is spread over many productions; another round would find the next ones.
- **Leave it.** The fuzzer can skip slow seeds (`seed.py --limit`), but mutation fuzzing grows
  inputs, and the parser of Phase 3 is to be proven against these checkers, which should not
  be the slow part of a conformance run.

## Consequences

- No spec definition and no checker contract changes; the change is in `formats/xml/spec/src/interp/`
  only, so it needs no ledger entry (AGENTS.md, rules for the spec).
- The migration touches most files in `formats/xml/spec/src/interp/` (about 850 mentions of `Vec<bool>`,
  most of them closure signatures; about 45 places that build or read vectors by hand), in
  several PRs.
- Proofs that reason about `Vec` operations on ends (`push`, `len`, `set`) move to the `Ends`
  methods' contracts. Proofs that only use `is_ends` are untouched.
- Expected gain: the per-node cost falls from `O(n)` to the size of the windows involved, which
  for the failing tries that dominate is zero. The measure of success is the eleven slow seeds
  and the W3C suite run, reported in each step's PR.
