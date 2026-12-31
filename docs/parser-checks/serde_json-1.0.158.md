# serde_json 1.0.158 against JSON, RFC 8259

- **Verdict:** with its default features, serde_json follows RFC 8259 in everything checked, within the limits that the RFC lets a parser set. With the feature `arbitrary_precision` or `raw_value` it does not: an object with one reserved name is misread or rejected.
- **Claim:** none about the standard. Its README only calls JSON "a ubiquitous open-standard format"
- **Source:** https://github.com/serde-rs/json, the crate on crates.io, read with `from_slice::<Value>`
- **Checked:** 2026-12-31, with `scripts/check-outside-parser.py json`, seed 20261231, 4,000,000 random texts

## Differences

| Input | Class | Pruvo | The parser | What it is |
|---|---|---|---|---|
| `"\uD800"` | ambiguity | `'<D800>'` | reject | As in [ledger 0002](../../formats/json/ledger/0002.md): yyjson and RapidJSON reject a lone surrogate escape |
| `1e309` | ambiguity | `1e309` | reject | As in [ledger 0003](../../formats/json/ledger/0003.md): RapidJSON rejects a number whose exponent is too large for binary64, even as text |
| `3e23` | allowed | `3e23` | `f44CFC3842BD1F071` | A number that is not rounded to the nearest binary64. RFC 8259 §6 lets a parser limit precision |
| `427E306` | ambiguity | `427E306` | reject | Ledger 0003 again: the value is too large, though the exponent is not. serde_json goes by the value, so it takes `0e309` |
| `{"$serde_json::private::Number":"1"}` | bug | the object | the number `1` | Only with `arbitrary_precision` |
| `{"$serde_json::private::Number":"x"}` | bug | the object | reject | Only with `arbitrary_precision` |
| `{"$serde_json::private::RawValue":"[1,2]"}` | bug | the object | the array `[1,2]` | Only with `raw_value` |
| `{"$serde_json::private::RawValue":"[1,2"}` | bug | the object | reject | Only with `raw_value` |

- Numbers were compared as binary64, with `-0` the same as `0`, not as they are written.
- The two reserved names are how serde_json passes such values around inside itself. RFC 8259 §4 gives no
  name a meaning, and §9 says that a parser must accept every text of the grammar. The fuzzer does not
  write these names: they were found by reading the source, and tried by hand. The first was reported in
  [serde-rs/json#845](https://github.com/serde-rs/json/issues/845), now closed. Cargo turns a feature on
  for the whole build, so a dependency can turn these on.
- Only the last of an object's members with one name was compared, in any order.

## What was run

- **JSONTestSuite**, at the commit in [PINS.md](../../PINS.md): 95 valid and 188 invalid files (and 35 that may go either way). 0 wrong.
- **Known differences:** the 4 inputs of the ledger and the script. 2 differ, listed above.
- **Fuzzing:** 6,025,981 texts, of which Pruvo accepts 2,102,615. 357,990 differ only for the reasons above, and 56,852 for others, which are the rounding and the large values above (see the next item). In 117,349 the parser stopped at a limit of its own.
- **The same texts with each number setting**, by a script that is not kept here:
  - `float_roundtrip`, which rounds correctly: no difference in value. Every rejection was a lone
    surrogate escape or a number too large for binary64.
  - The default: the same verdicts and values, but for 30,876 of the 695,379 numbers read, each one or
    two binary64 steps from the nearest. In a separate test of 321,176 numbers of up to 17 digits, 21%
    were one step off and 0.1% two.
  - `arbitrary_precision`: every number kept as text, with none too large, and an exponent always
    written with `e` and a sign (`1E5` gives `1e+5`).
  - `from_str` and `from_reader` gave the same as `from_slice` for every text.
- **Faults put in front of the parser**, to show that this run finds them:
  - takes a comma before `]`: found, `[,]`
  - takes `01` as a number: found, `[01]`
  - drops `\u0000`: found, `"\u0000"`

## Limits

With its default settings, serde_json stops at 128 nested arrays or objects ("recursion limit exceeded"), so
127 is the most it reads. The feature `unbounded_depth` lets a program turn that off. RFC 8259 §9 allows
limits on depth, on the range and precision of numbers and on the characters of strings. Integers from
-2^63 to 2^64-1 are kept exactly, and larger ones become binary64.

Reading into a `Value` keeps the last of several members with one name, without an error. RFC 8259 §4
says only that names should be unique. Reading into a program's own types was not checked.

This is evidence from tests, not a proof: Pruvo's parser is proven, and this one was compared with it.
