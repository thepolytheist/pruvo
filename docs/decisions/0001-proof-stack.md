# 0001: Proof stack

- **Status:** Proposed. Pending the week-1 spike (plan step 0.2).
- **Date:** 2026-11-28

## Context

The spec, proofs and implementation need a proof stack. The plan's default is Verus, which
keeps spec, proofs and implementation in Rust (Vest shows the approach works for parsers).
The fallback is a Lean 4 spec with Aeneas-style extraction of the Rust implementation.

## Current state

The repository skeleton assumes Verus, pinned in [PINS.md](../../PINS.md):

- `spec/` and `parser/` are Verus crates (`[package.metadata.verus] verify = true`).
- CI runs `cargo verus verify --workspace`.
- Production [2] `Char` is specified (`p_char`) with an executable `is_char` proven equal to
  it. That is a smoke test of the toolchain, not the spike.

## Spike (to do)

Time-boxed to 3 days. Write in Verus:

1. `Char` (done as a smoke test) and `Name` (productions [4], [4a], [5]).
2. One well-formedness constraint end to end, with a rule ID, for example
   `WFC-ELEMENT-TYPE-MATCH`.

Record for each: lines of spec and proof, verification time, places Verus fought back
(mutual recursion, sequences, quantifier triggers), and how readable the spec is to someone
holding the W3C text.

## Decision

To be filled in after the spike: Verus, or Lean 4 + extraction, with the evidence above.
