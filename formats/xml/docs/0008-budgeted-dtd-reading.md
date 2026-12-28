# 0008: The budget applies while the DTD is read (amends T4a, part 2)

- **Status:** Accepted; implemented in #50 (the budgeted reading) and the PR of ledger 0016
  (the verdict, the measures and the amended T4a)
- **Date:** 2026-12-03
- **Plan step:** Phase 1, step 4 (plan §4); PR 3b of [decision 0007](0007-parameter-entities.md);
  theorem T4 (plan §6.2), amending the statement frozen by
  [decision 0006](0006-entity-expansion.md)

## Context

Decision 0007 (decision 2, by the user) puts parameter-entity inclusions under the one
expansion budget of decision 0006. PR 3a (ledger 0015) made entities bind and expand over the
DTD as read (`params::dtd_text`). It left the budget out, so the checker reads the whole DTD
before any limit applies.

That reading can be exponentially long. A chain of `k` parameter entities, each including the
previous one twice, reads as `2^k` declarations:

```text
<!ENTITY % a0 '<!ENTITY e "x">'>
<!ENTITY % a1 '&#37;a0;&#37;a0;'>  ...  <!ENTITY % ak '&#37;ak-1;&#37;ak-1;'> %ak;
```

T4a part 2, as frozen by decision 0006, says that a `ResourceLimit(l)` outcome implies an
expansion exists and that No Recursion, `content` ([43]) and `AttValue` ([10]) hold. All of
these depend on the bindings of the *whole* DTD as read. So a checker can report a limit only
after finishing the exponential read, and a budget that bounds the whole document then bounds
the checker's verdict but not its work.

## Decision (by the user, 2026-12-03)

**Budget the reading.** The internal subset is read in document order with the budget. Its
first event decides:

- a reading failure (decision 0007: Entity Declared, No Recursion, PE Between Declarations) is
  `NotWellFormed(rule)`;
- a limit exceeded first is `ResourceLimit(l)`.

Only a reading that completes within the budget goes on to the other constraints and the
document element's expansion. libxml2 behaves the same way: it stops at its amplification
limit, whatever comes after. T4a part 2 is amended to allow this outcome. Parts 1 and 3 are
unchanged.

## Encoding

**Measures of the reading.** Each included parameter-entity reference counts like a general
entity reference in decision 0006:

- one expansion (count `+1`);
- at depth one more than the inclusion that contains it (a reference in the internal subset
  itself is at depth 1);
- it copies its replacement text (size `+ r.len()`; the two spaces of §4.4.8 are not
  counted).

The DTD's measure is `(deepest depth, total count, total size)` over the inclusions of the
reading. A reference that is not read (external, undeclared before it, §5.1) costs nothing.

**The budgeted reading** (new, `params.rs`). It mirrors `read_item` / `read_text` and threads
the measure so far. At each reference that is read, it makes the reference's own checks first
(Entity Declared, No Recursion, PE Between Declarations, in the order of `read_item`). It then
adds the inclusion to the measure. If the measure now exceeds the budget, the reading stops
with the first limit exceeded, in the order depth, count, size (as `spec_expansion_result`
orders them). Results:

- `Ok(text, cut, measure)`, whose text is that of `dtd_read`;
- `Fail(rule)`, the same failure as `dtd_read`;
- `Limit(l)`.

Lemmas relate it to `dtd_read`: on `Ok` and `Fail` the results agree. With a budget at least
the DTD's measure, the reading never returns `Limit`.

**Measures of the document.** `doc_measures` combines the DTD's measure with the document
element's: the deeper depth, and the sums of counts and sizes. The two expansions are
independent, so depths do not add. This is a change to an existing definition, with a ledger
entry.

**The outcome.** `spec_expansion_result(s, b)` becomes:

1. not [1] `document`: `NotWellFormed(P1Document)`;
2. the budgeted reading of the internal subset (of a split with an element, as `dtd_fails`
   now): `Fail(rule)` gives `NotWellFormed(rule)`; `Limit(l)` gives `ResourceLimit(l)`
   (`dtd_limit(s, b, l)`);
3. as now: the constraints over the DTD as read, then the first limit the combined measures
   exceed, else `WithinBudget`.

`dtd_fails` keeps its meaning for a reading that completes; with the budget, a failure after
the limit point is not reached.

**T4a, amended.** Part 2 becomes:

```text
forall|l: Limit| spec_expansion_result(s, b) == ResourceLimit(l) ==>
    dtd_limit(s, b, l)
    || ((exists|e| doc_expansion(s, e)) && wfc_no_recursion()(s) && entities_content()(s)
        && entities_att_text()(s) && exceeds(s, b, l))
```

`dtd_limit(s, b, l)` says that the budgeted reading of the document's internal subset stops at
`l`: a prefix of the reading in document order already exceeds the budget's `l` measure. A
limit no longer implies the other constraints when the DTD's reading reached it first.

- Part 1 (within budget: an expansion exists, its length is bounded, and every measure is
  within the budget) is unchanged. `doc_measures` now includes the DTD's measure, so the
  bound covers the whole document.
- Part 3 (monotone in the budget) is unchanged. It still holds: a reading that completes
  within `b` completes within any larger budget, with the same text.

**The checker.** It reads with the budget (`dtd_read_x` gains a budgeted form). It stops as
soon as a limit is exceeded, so its output is at most `x.len() + 2 * max_count + max_size`
characters, and the work after it is bounded by the budget too. This closes the concern raised
in review of #48: `check_expansion` and `check_entity_refs` no longer read an unbounded DTD.
`check_entity_refs` has no budget: it takes `DEFAULT_BUDGET` for its reading, and a reading
over it reports nothing for those rules (they are checked by `check_expansion`, which reports
the limit).

## Alternatives considered

- **Keep T4a; read each inclusion once.** Prove that re-including an entity adds no binding,
  replacement text or Legal Character fact, so a checker can skip repeats and stay
  polynomial. T4a stays frozen, but that proof is large (several PRs), and the spec's DTD as
  read remains exponential.
- **Measures only.** Add the DTD's measure to `doc_measures` and keep the full read. This is
  the smallest change, but the checker stays exponential on hostile input.

## The PRs

1. This record, with the amended statement, for review.
2. New items: the budgeted reading and its measure, with their checker and proofs, and the
   lemmas relating them to `dtd_read`.
3. Spec change with its ledger entry: `doc_measures` with the DTD's measure,
   `spec_expansion_result` with `dtd_limit`, and the amended `t4a_statement`. T4a's proof
   and the checkers are updated.
4. Tests, including the doubling chain above, and the benchmark.

## Follow-up: the budgeted reading (PR 2)

`params::read_item_b` and `read_text_b` mirror `read_item` and `read_text`, with the budget
`lim = (depth, count, size)` and the measure so far. `measure_inc` adds an inclusion and
`first_over` names the first limit exceeded. `dtd_read_b` reads at fuel `lim.0 + 1`: the depth
limit stops any nesting before that fuel runs out (`interp::params::lemma_depth_text_b`), so
no least-fuel choice is needed. Proven in `interp::params`:

- `lemma_dtd_read_b`: the budgeted reading never runs out of fuel, and it either stops at a
  limit or agrees with `dtd_read` (same text and cutoff, or the same failure).
- `lemma_dtd_read_b_budget`: a reading that succeeds reads the same under any budget its
  measure fits, so under any larger budget (T4a part 3).
- `lemma_dtd_read_b_within`: a successful reading's measure is within its budget.
- `dtd_read_bx` equals `dtd_read_b`. Its fuel is the smaller of `lim.0 + 1` and `x.len()`, and
  both suffice.

No existing definition changes here; PR 3 puts the reading into `doc_measures` and
`spec_expansion_result`.

## Follow-up: the verdict, the measures and T4a (PR 3, ledger 0016)

- **Spec (`expansion.rs`):**
  - `dtd_fails(s, b, rule)` and `dtd_limit(s, b, l)` are about the budgeted reading. They come
    right after [1] `document` in `spec_expansion_result`.
  - `doc_measures` combines `dtd_measure` with the element's measure (`combine_doc`).
  - `t4a_statement` part 2 is amended as above.
- **Checker (`interp::entities`):**
  - `dtd_events` finds the first reading event over every candidate subset.
  - `check_expansion` maps that event to the outcome. Once every reading succeeds
    (`all_ok`), it checks the element's measures against the budget less the DTD's (`bsub`,
    `lemma_over_bsub`).
  - `check_expansion_constraints` and `check_entity_refs` read with `DEFAULT_BUDGET` and report
    nothing when that reading stops at a limit (`dtd_stops`).
  - Constraints 8 to 10 of the search stay, over the reading without a budget (`dtd_fails_u`).
    They hold whenever every budgeted reading succeeds (`lemma_no_event`).
- **T4a (`interp::t4a`):**
  - Part 3 follows from `lemma_dtd_read_b_budget`.
  - Part 1's length bound takes the DTD's measure from the budgeted reading within `b`.
