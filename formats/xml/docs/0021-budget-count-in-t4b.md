# 0021: The budget's count in T4b's `N`

- **Status:** Proposed. The user chose to add `b.max_count` to `N` on 2026-12-17, over a separate
  linear term for the count and over a spec change. The amended `work_bound` is in
  `formats/xml/parser/src/theorems.rs` with this record, and is frozen with the rest of T4b.
- **Date:** 2026-12-17
- **Plan step:** Phase 3, decision 0018 step 5 (expansion), before the T4b bound of the outcome of
  expansion. It amends T4b (decision 0017, amended by decisions 0019 and 0020), whose statement is
  frozen, so it needs this record.

## Context

T4b bounds the parser's steps by `work_bound(x, b, out)`. Its first term is
`WORK_C · N · (lg N + 1)` with `N = x.len() + b.max_size + out + 1` (decision 0017). `b.max_size`
is in `N` because expansion can produce that many characters from a short input.

The budgeted reading of the internal subset (`params::dtd_read_b`, decision 0008) has a cost that
this `N` does not bound. Each inclusion of a parameter entity:

- counts one in the count measure, which `b.max_count` limits (`params::measure_inc`);
- adds the length of the replacement text to the size measure, which `b.max_size` limits;
- writes the replacement text as read, between two spaces, into the DTD as read
  (`params::read_text_b`).

An entity whose replacement text is empty adds nothing to the size measure, but every inclusion of
it still writes two spaces and costs the reader steps. Nested references multiply the inclusions,
so a short subset can make up to `b.max_count` of them. With `b.max_size` small and `b.max_count`
large, the reading's work and the DTD as read grow with `b.max_count`, while `N` does not.

The parser's reading is already proven within `readbm::cap_b`, `RK · (|x| + size + 3 · count) + RK`.
The `3 · count` term is the one `N` lacks. The stages after the reading (decision 0020) read the DTD
as read, so its length, which can reach `|x| + size + 2 · count`, carries the same term into them.

## Decision

Add the budget's count to `N`:

```text
N = x.len() + b.max_size + b.max_count + out + 1
```

The rest of `work_bound` is unchanged: the three terms keep their form, and the factor
`lg N + 1` applies to each.

## Alternatives considered

- **A separate linear term `WORK_C · b.max_count`.** Tighter, since the count would not enter the
  `lg N` factor. But the DTD as read, whose length the count bounds, is searched by the later
  stages with sorted lookups, so the logarithmic factor applies to it as well. Keeping one `N` is
  simpler to state and to prove.
- **A spec change: count the two spaces of each inclusion in the size measure.** Then
  `b.max_size` alone would bound the DTD as read. It would change which documents meet the size
  limit, against libxml2's and expat's measures (decision 0008), and the rule is no spec changes
  except for bugs. This is not a bug in the spec; the budget limits what it says it limits.

## Consequences

- `formats/xml/parser/src/theorems.rs`: `work_bound` uses the new `N`. T4a, T5, T6, T7 and the entry point's
  signature are unchanged.
- The bound grows only with a budget that allows many inclusions. With the default budget the
  count is the same order as the size, so the bound changes by a constant factor.
- The T4b proof of the outcome of expansion (`xoutcome::expansion_result`) can now bound the
  reading's cost (`cap_b`) and the stages that read the DTD as read.
