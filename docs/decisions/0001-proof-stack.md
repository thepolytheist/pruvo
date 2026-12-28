# 0001: Proof stack

- **Status:** Accepted on merge: **Verus**. Lean 4 + extraction stays the documented fallback.
- **Date:** 2026-11-28
- **Spike:** plan step 0.2, done in one session (well under the 3-day time box)

## Context

The spec, proofs and implementation need a proof stack. The plan's default is Verus, which
keeps spec, proofs and implementation in Rust (Vest shows the approach works for parsers).
The fallback is a Lean 4 spec with Aeneas-style extraction of the Rust implementation.

The spike's job was to find out whether Verus can express the spec readably and prove
executable checkers equal to it with reasonable effort, before committing to it. It covered:

1. Production [2] `Char`.
2. Productions [4] `NameStartChar`, [4a] `NameChar` and [5] `Name`.
3. One well-formedness constraint end to end, with a rule ID: **Element Type Match**
   (`WFC-ELEMENT-TYPE-MATCH`), on a deliberately small fragment of production [39],
   `"<" Name ">" "</" Name ">"`.

## What was built

| Item | Spec (`formats/xml/spec/src/`) | Checker + proof (`formats/xml/spec/src/interp/`) |
|---|---|---|
| [2] `Char` | `p_char`: a disjunction of ranges | `is_char`, proof automatic |
| [4], [4a] | `p_name_start_char`, `p_name_char` | `is_name_start_char`, `is_name_char`, automatic |
| [5] `Name` | `p_name(s: Seq<u32>)`: `forall` over positions | `is_name(&[u32])`: one loop, 3-line invariant |
| Fragment of [39] | `p_bare_element`: `exists start, end` such that `s == <start></end>` | `check_bare_element` |
| Element Type Match | `wfc_element_type_match`: `forall` decompositions, start == end | same checker |
| Rule IDs | `enum Rule`, `enum WfResult`; `Rule::id()` gives `"WFC-ELEMENT-TYPE-MATCH"` | n/a |

Every checker is proven to *equal* its spec (`ensures r == spec(...)`), which is soundness
and completeness together. The WFC checker is proven to report the right rule for every
input: grammar failure, constraint failure, or well-formed. No `assume`, `admit` or
`external_body` anywhere.

The spec is written semantically, not as an algorithm: the element fragment is an
existential over all ways to split the input, and the WFC quantifies over all of them. The
checker scans for the first `>`, and the one real proof obligation is that this finds *the*
split, so the checker and the spec agree on inputs where a naive reading might not. A
single 42-line lemma (`lemma_decomposition_is_unique`) discharges that.

## Results

| Measure | Result |
|---|---|
| Spec lines (non-blank, non-comment) | 95 |
| Checker + proof lines | 207, of which 42 are the uniqueness lemma |
| Verification conditions | 18, all verified |
| Verification time for `pruvo-xml-spec` | 1.3 s total, 0.2 s in Z3 (`cargo verus focus -p pruvo-xml-spec -- --time`) |
| Wall time, edit-verify loop | ~25 s (`cargo verus focus`, mostly compilation) |
| Wall time, full `cargo verus verify --workspace` | ~1 min 45 s; Verus re-verifies vstd every run |
| Attempts until the main lemma verified | 1 |
| Mutation check | 4 of 4 injected bugs rejected with "postcondition not satisfied": off-by-one in a `NameStartChar` range, missing `#xB7` in `NameChar`, WFC reported as the wrong rule, end-tag name sliced one character early |
| Differential check of `Name` | 126,976 documents (every BMP code point except surrogates, as `<c/>` and `<acb/>`) through the verified `is_name`, libxml2 2.15.4 and expat 2.11.0: **2 disagreements, both explained** ([ledger 0001](../../formats/xml/ledger/0001.md), namespace processing), reproducible with `formats/xml/oracle/spike/name_diff.py` |

## Where Verus pushed back

None of these were blockers; all are now written down in `AGENTS.md`.

- **Erased imports.** `spec fn` items do not exist in a normal `cargo build`, so imports of
  them must be behind `#[cfg(verus_only)]`. `cargo verus` does not catch this; only a plain
  build or `cargo test` does. CI runs both, so it cannot slip through.
- **`spec const` vs `#![forbid(unsafe_code)]`.** Verus expands `spec const` into an `unsafe`
  block, which the crate-level `forbid` rejects. A plain `pub const` works in spec and exec
  code alike, and is better anyway: the checker can use `LT`/`GT` instead of hex literals.
- **`nat` vs `int`.** `Seq::len()` is `nat`; arithmetic that becomes an index needs `as int`.
  Compile errors, quickly fixed.
- **Clippy.** `manual_range_contains` (allowed workspace-wide; explicit comparisons mirror
  the grammar) and `len_zero` (`is_empty()` works fine in Verus).
- **Full verification re-checks vstd** (~1.5 min) on every `cargo verus verify`. Local
  iteration should use `cargo verus focus`; CI keeps the full run.

## Not tested by the spike

These are the risks the plan names. The spike is too small to retire them, and they are
what to watch in Phase 1:

- **Mutual recursion** across the grammar (element, content, entity expansion). The
  fragment has none.
- **Proof scale.** 18 obligations in 1.3 s says nothing about 500.
- **Supplementary planes.** The differential check covered the BMP; code points above
  `#xFFFF` are covered by unit tests at range boundaries only.
- **Lean was not spiked.** The decision rests on Verus doing well, not on a side-by-side
  comparison. Revisit if Phase 1 hits a wall: proofs that need restructuring every time the
  grammar grows, or verification time growing faster than the spec.

## Decisions made along the way

- **Code points are `u32`** in the spec (`Seq<u32>`). `p_char` excludes surrogates and
  values above `#x10FFFF`, so nothing is lost compared with `char`, and the decoder (Phase 3)
  can hand over raw values that the spec then judges. Revisit if `char` gives Verus more to
  work with.
- **Spec and proof live in separate files.** Definitions are in the top-level modules of
  `formats/xml/spec/src/`; checkers and proofs are in `formats/xml/spec/src/interp/`. A diff that touches only
  `interp/` cannot change what the spec says, which makes the "never change the spec and a
  proof together" rule mechanically checkable (plan §6.3 step 4).
- **Rule IDs are an enum** proven in the checker's postcondition, with stable strings
  mapped outside Verus. Productions that fail get `P-<number>-<NAME>` IDs.

## Decision

**Verus.** It expressed both a range-based production and a quantified, semantic
constraint readably, proved checkers equal to them with little effort and short
verification times, and the proofs demonstrably catch real bugs. The friction was all
tooling, and all of it has a recorded workaround. Lean 4 + extraction remains the fallback
if the untested risks above materialize.
