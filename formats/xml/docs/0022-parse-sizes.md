# 0022: Sizes `parse` requires

- **Status:** Proposed. The user chose, on 2026-12-21, a precondition on `parse` together with a
  charge for defaulted attributes' names ([ledger 0062](../ledger/0062.md)), over a spec-level
  size limit and over a precondition stated on the parser's internal values. It amends the entry
  point of decision 0017, which is frozen, so it needs this record.
- **Date:** 2026-12-21
- **Plan step:** Phase 3, decision 0018 step 7 (the entry point).

## Context

Decision 0017 froze `parse(x: &[u8], b: Budget) -> (OutcomeX, Ghost<nat>)` with no precondition,
and with T7 exact: the outcome is the spec's in every case. The parser's stages are proven under
size facts that their arithmetic and their tables need (`docresult::stage_sizes_ok`):

1. `cascade::sizes_ok`: Bind's reading of the internal subset stays within `usize::MAX / 8`
   (`dtree::size_ok` of the declaration tree's `S` and `m`, decision 0019);
2. the DTD as read is shorter than `usize::MAX / 16`, for the tree's walk (`ptstage::tree_x`);
3. the tree's events weigh less than `nsuniq::UMAX` with their attributes' names and values
   (`nsptab::vsz`), for the namespace stages, whose sort keys hold a namespace name's index in one
   `u32` character above the Unicode range.

None of them follows from the types alone. Verus knows that a slice is shorter than `usize::MAX`,
not that the memory it would take to build these values exists. Returning `ResourceLimit` when a
fact fails would break T7, since the spec's outcome is then something else. Three ways out were
weighed:

- a precondition on `parse` in terms of what the caller can check: the input's length and the
  budget;
- a new spec-level limit, so that the spec itself refuses such documents;
- a precondition stated on the parser's internal values (fact 1 to 3 as they are).

The first is chosen. A caller can check it before parsing, and the spec keeps its meaning. The
FFI shim (Phase 4) refuses larger inputs or budgets with its own error, outside the proof. The
third would leave callers with a precondition they cannot check without parsing. The second would
add a rule to the spec for a limit of the machine, not of XML.

The budget bounds the tree's characters only once a defaulted attribute's name is charged
(ledger 0062). Before it, a document of a few hundred bytes could give a tree whose names exceed
any fixed bound, and fact 3 would not follow from any bound on `x` and `b`.

## Decision

`parse` gains a precondition:

```text
pub fn parse(x: &[u8], b: Budget) -> (res: (OutcomeX, Ghost<nat>))
    requires
        x.len() <= MAX_INPUT,
        b.max_depth <= MAX_BUDGET && b.max_count <= MAX_BUDGET && b.max_size <= MAX_BUDGET,
        usize::MAX == u64::MAX,
    ensures parse_contract(x@, b, res.0, res.1@)
```

with `MAX_INPUT = MAX_BUDGET = 2^24` (16,777,216). The default budget (decision 0006: depth 64,
100,000 expansions, 10,000,000 characters) is within it. `parse_contract` and T1 to T8 do not
change.

The verified parser targets 64-bit platforms. `parse` also requires `usize::MAX == u64::MAX`, a
fact of the build that the FFI's callers hold on every platform the project supports. Fact 1 below
is quadratic in the input, and on a 32-bit target it would not fit `usize::MAX / 8` for inputs this
long. The fact is stated where it is needed, not as a crate-wide `global size_of usize == 8`, which
would change what every other proof in `formats/xml/parser/` sees.

The three facts are then proven from the precondition, in `formats/xml/parser/src/`, before `parse` lands:

1. **Bind's sizes.** Every child in the declaration tree is shorter than the item that declares it
   (`ipd_rt(it).len() < it.len()`, in `kids_sum`), so `tree_sum(t, true) <= |t|² + |t| + 1` and
   `tree_sum(t, false) <= |t| + 1`. Both are far below `usize::MAX / 8` for `|t| <= 2^24`.
2. **The DTD as read.** The budgeted reading copies at most `b.max_size` characters of replacement
   text and writes two spaces per inclusion, at most `b.max_count` of them
   (`readbm::cap_b`), so its length is at most `|x| + b.max_size + 2 · b.max_count`.
3. **The tree's weight.** For a document that passes every rule through the tree's limits, the
   tree's events, counted once each with their attributes' names and values (`nsptab::vsz`), weigh
   at most `3 · (|t| + b.max_size)` (`interp::dweight::lemma_tree_weight`). Everything but the
   defaulted attributes weighs at most three times the document element's text and the size of
   its references' measures, which `doc_measures` counts (`interp::wsim`, a simulation of the
   tree's trace against its references, as in `interp::notree`; normalized attribute values are
   bounded as expansions are in T4a, `interp::treeweight`). The defaulted attributes weigh at most
   what applying them is charged: the value, its references' size and one (ledger 0061), and the
   name (ledger 0062). Both measures are parts of `tree_measures`, which the size limit bounds. With
   `|t|` and `b.max_size` at most `2^24`, the weight is below `2^27`, so `nsuniq::UMAX` (`2^28`)
   stays as it is.

## Consequences

- `formats/xml/parser/src/theorems.rs` states the precondition with `parse`, and `lib.rs` exposes `parse`
  (decision 0018, consequences).
- The FFI shim checks the two bounds and reports oversized inputs or budgets with an error of its
  own. A document of more than 16 MiB cannot be parsed by the verified parser. Raising the limits
  later needs a new record, and is a matter of the constants in the lemmas above, not of the proof
  structure.
- Lemma 3 is the first half of T4c (decision 0017): a bound on the raw tree from the input and the
  budget.
