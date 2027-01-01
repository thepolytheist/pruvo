# CBOR 0002: The spec's shape and its theorems

- **Status:** Accepted 2027-01-01 (#338). The statements named in section 2 are frozen, and changing one needs a new
  record.
- **Date:** 2027-01-01

## Context

[Record 0001](0001-scope.md) says what CBOR's spec accepts and what is to be proven of it. This one says how the spec
is written and where each theorem is.

## Decision

### 1. The spec: `formats/cbor/spec` (`pruvo-cbor-spec`)

| Module | What it holds |
|---|---|
| `item` | An encoded item, the bytes it is written as (`write`), which items there are (`item_ok`), and `depth` |
| `read` | Reading from the left, with the rule broken first |
| `float` | Widening binary16 and binary32 to binary64, on bits |
| `valid` | UTF-8 text, equal keys, and no duplicate keys |
| `deterministic` | The four requirements of §4.2.1 |
| `outcome` | `well_formed_result`, `valid_result` and `deterministic_result` of any bytes and depth limit |
| `appendix_c` | The RFC's pseudocode. Nothing else uses it |
| `rules` | The stable IDs |

- **Acceptance comes from writing, the rule from reading.** An input is well-formed when it is `write(t)` for some
  item `t`. Reading only names the rule for an input that is not. So the part that says what CBOR is has one case for
  each major type and no positions, and a mistake in reading cannot accept or reject anything.
- **A map is a flat list** of key, value, key, value, as §3.1 words it. A list of an odd length is no item.
- **Each level reports the first rule in the order of record 0001's tables**, over the whole item, and not the first
  place where any rule is broken. So a duplicate key before ill-formed text gives `CBOR-UTF8`.
- **-0.0 and 0.0 are one key and two values.** §5.6.1 makes them the same key. §4.2.1 gives each its own encoding. So
  `same` takes the comparison of floats as a parameter, `same_key` uses the first and the uniqueness theorem the
  second (`interp::unique::same_value`).

- **Tags are not interpreted**, at the third level either. So a bignum that would fit in an integer passes as
  deterministic, though §3.4.3 would have a decoder that knows tag 2 refuse it ([ledger 0002](../ledger/0002.md)).

### 2. What is proven

Each holds for every input, with no `assume`, `admit` or `external_body`.

| Statement | Where in `spec/src/interp/` |
|---|---|
| Reading gives `t` exactly for the bytes of `t` | `read::theorem_read`, `theorem_well_formed` |
| An input has at most one item | `read::theorem_one_item` |
| No well-formed input starts with another | `read::theorem_prefix_free` |
| Appendix C's pseudocode accepts exactly the well-formed inputs | `appendix_c::theorem_appendix_c` |
| The rule is `CBOR-TRUNCATED` exactly when some bytes added at the end give a well-formed item | `truncated::theorem_truncated` |
| Widening loses nothing: no two numbers of one width widen to the same bits | `float::theorem_widen_injective` |
| `same_key` is reflexive, symmetric and transitive | `same::theorem_same_key` |
| Two inputs that are accepted as deterministic and stand for the same value are the same bytes | `unique::theorem_deterministic_unique` |
| The checker gives the spec's outcome at each level | `outcome::check_well_formed`, `check_valid`, `check_deterministic` |

That every input has exactly one outcome needs no theorem: the three results are functions, and their definitions are
proven to end.

`lists` states each predicate that recurses over a list as one about every item, so a reviewer need not read the
recursion.

### 3. The checker

It scans the input in one loop with its own stack, so a million nested arrays cannot exhaust the call stack. Only an
item within the depth limit is then built, by recursion. It compares every two keys of a map and has no work
bound, and it is not offered as a parser (record 0001, section 6).

`spec/examples/outcomes.rs` runs it on inputs in hexadecimal, for comparing it with other tools.

### 4. What is trusted

- The modules of section 1 except `appendix_c`, against the RFC, with `core/src/utf8.rs`.
- `view` and `outcome_view` in `interp/result.rs`, which say what item the checker's result stands for, and
  `same_value`.
- Verus and its SMT solver, the Rust compiler, and the hardware.

## How it was checked

| Check | Result |
|---|---|
| Appendix A's 81 examples and Appendix F's 94 malformed ones | 81 valid; 94 rejected by the rule of their heading |
| The checker against record 0001's trial script, which was written first and separately | 503,806 inputs, which reach every rule and the limit; no difference |
| Widening against the processor's | Every binary16 number that is not a NaN, and about 65,000 binary32 ones |
| 9 mistakes made in the checker on purpose | Verus rejects each one |
| 7 mistakes made in the spec on purpose | Each fails a proof |

The script was adapted in one point, to report rules in the order of the tables.

## Consequences

- The rest of the milestone (record 0001, section 9) followed: [fuzzing](../fuzz/README.md) against other parsers, CBOR in
  `scripts/check-outside-parser.py`, and the [effort record](0003-effort.md).
- CBOR's rules and where they are encoded are in [traceability.md](traceability.md).
