# CBOR 0003: The effort, beside the other formats'

- **Status:** Record of what was measured, for [decision 0016](../../../docs/decisions/0016-format-roadmap.md),
  section 1, and the last item of CBOR's [first milestone](0001-scope.md)
- **Date:** 2027-01-01

[JSON's record](../../json/docs/0003-effort.md) says how these numbers are counted and what they leave out. CBOR should
show what a binary format costs. It has no parser, so its column is the cost of a specification that is proven
consistent and tested, and not of a whole format.

## The numbers

CBOR is counted at `40cee4a`, in #339. The other columns are those of their records.

| | JSON | TOML | HTML, tokenizer | CBOR, no parser |
|---|---|---|---|---|
| Pull requests, without the scope | 4 | 2 | 3 | 2 (#338, and #339 for the fuzzing) |
| From the spec's opened to the last opened | 9 hours | 4 hours | 23 hours, to the parser's | 3.3 hours, 2.4 of them until the spec's merge |
| Rules of the standard | 22 grammar rules | 74 | 84 states | 8 major types |
| Rule IDs, with limits | 7 | 8 | not in its record | 14 |
| Trusted spec, lines | 523 | 1,241 | 1,960, and a table | 865 |
| Everything else in the verified crates, lines | 5,134 | 12,484 | 6,393, and a generated table | 4,424, and 172 for Appendix C's pseudocode |
| of these, in `proof fn`s | 2,743 | 6,541 | 664 | 2,354 |
| `proof fn`s | 138 | 334 | not in its record | 108 |
| **Verified lines per trusted spec line** | **10** | **10** | **3** | **5** |

Lines per rule are left out: 8 major types are not comparable with grammar rules.

**The core.** CBOR added nothing to it. It uses the UTF-8 decoder and its proof (`utf8.rs`, `decode.rs`) and nothing
of the grammar layer.

## What it shows

- **The method holds for a binary format, with one change of shape.** The spec says how each item is written as bytes, and an
  input is well-formed when it is what some item is written as. There is no grammar to transcribe.
- **The values cost more than the bytes.** Most rules are about what an item means: equal keys, the shortest form of a
  number, and the one deterministic encoding of a value. Reading the bytes is the simple part.
- **Other people's proofs are a new kind of reference.** Vest and EverCBOR are verified against specifications of their own.
  They differ from Pruvo's only in what they leave out.
- **The specification had no fault that the comparison could find.** The [ledger](../ledger/README.md) has 14 entries: 4 faults
  in other parsers, 3 ambiguities, 4 settings and 3 features that a parser leaves out. None is a fault in the spec, as in
  JSON's and TOML's ledgers, and chapter 5 of the [method guide](../../../docs/method/05-explain-every-disagreement.md) says
  why that alone settles nothing.
- **A planted fault in the fuzzer's own test was worth it.** Taking two tags with different numbers for one key was
  missed in 100,000 inputs, because random keys were never that close. The generator was changed, and finds it.

## What it does not show

- **What a parser would cost.** The hard part would be a bound on the work of finding duplicate keys (record 0001,
  section 10).
- **What it costs without the other formats.** The way of working, the scripts and the fuzzer's design were there already.
- **The hours are of agents' work** and leave out the scope record (#337) and its trial. The person's review time was
  not measured.
