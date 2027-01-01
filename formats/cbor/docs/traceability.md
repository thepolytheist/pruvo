# CBOR traceability

Each rule of RFC 8949 in scope, the spec function that encodes it and its rule ID. Update this file in the same PR as
any change to the spec. The modules are those of `formats/cbor/spec/src/`. The proofs about them are in `interp/`,
listed in [record 0002](0002-theorems.md).

RFC 8949 defines items in prose, by major type, and not by numbered productions. So the spec has one case for each
major type, and one predicate or test for each rule. `spec/tests/rfc8949.rs` has a test named after each ID, and runs
the examples of Appendices A and F.1.

| Source | Rule | Spec function | Rule ID |
|---|---|---|---|
| §3 | Initial byte, argument, the widths it can have | `item`: `initial_byte`, `width_info`, `head`, `fits`; `read`: `major`, `info`, `read_argument` | `CBOR-TRUNCATED` |
| §1.2 | Network byte order | `item::big_endian`, `read::number` | n/a |
| §3 | Additional information 28 to 30 is reserved | `read::initial_rule` | `CBOR-RESERVED-INFO` |
| §3 | Additional information 31 with major type 0, 1 or 6 | `read::initial_rule` | `CBOR-INDEFINITE-LENGTH` |
| §3.1 | Major types 0 and 1: integers | `item::write`, `read::read_item` | `CBOR-TRUNCATED` |
| §3.1 | Major types 2 and 3: definite-length strings | `item::write_chunk`, `read::read_chunk` | `CBOR-TRUNCATED` |
| §3.1 | Major types 4, 5 and 6: arrays, maps, tags | `item::write`, `write_all`, `item_ok`, `all_ok`; `read::read_item`, `read_items` | `CBOR-TRUNCATED` |
| §3.2.1, §3.2.2 | The "break" and indefinite-length arrays and maps | `item`: `indefinite_head`, `break_code`, `write`; `read::read_until_break` | `CBOR-BREAK` |
| §3.2.3 | Indefinite-length strings and their chunks | `item`: `write_str`, `write_chunks`; `read`: `read_str`, `read_chunks` | `CBOR-STRING-CHUNK` |
| §3.3 | Simple values, and the two-byte ones below 32 | `item`: `write`, `item_ok`; `read::read_simple` | `CBOR-SIMPLE-VALUE` |
| §3.3; Appendix D | Floating-point numbers of three widths | `item::write`, `read::read_simple`; `float`: `widen_half`, `widen_single` | n/a |
| §1.2; Appendix C | The input is exactly one item | `outcome::well_formed`, `read::read`; `appendix_c::accepts` | `CBOR-TRAILING-DATA` |
| Appendix C | The RFC's pseudocode | `appendix_c` | n/a |
| §3.1, §3.2.3, §5.3.1 | Text, and each chunk of it, is UTF-8 | `valid`: `text_valid`, `texts_valid`, with `pruvo_core::utf8::utf8_decode` | `CBOR-UTF8` |
| §5.3.1, §5.6 | No two keys of a map are equal | `valid`: `keys_distinct`, `maps_valid` | `CBOR-DUPLICATE-KEY` |
| §5.6.1; erratum 8589 | When two keys are equal | `valid`: `same`, `same_key`; `float::same_number` | `CBOR-DUPLICATE-KEY` |
| §4.2.1 | Arguments are as short as possible | `deterministic`: `shortest`, `arguments_shortest` | `CBOR-DET-ARGUMENT` |
| §4.1, §4.2.1 | Floating-point numbers are as short as possible | `deterministic`: `has_half`, `has_single`, `floats_shortest` | `CBOR-DET-FLOAT` |
| §4.2.1 | No indefinite lengths | `deterministic::lengths_definite` | `CBOR-DET-LENGTH` |
| §4.2.1 | Keys in the bytewise order of their encodings | `deterministic`: `bytes_before`, `keys_sorted`, `maps_sorted` | `CBOR-DET-KEY-ORDER` |
| §10 | A limit on nesting | `item::depth`, `outcome::well_formed_result` | `LIMIT-NESTING-DEPTH` |

Left out: what tags mean (§3.4, §5.3.2), and with it the preferred serialization of bignums
(§3.4.3, [ledger 0002](../ledger/0002.md)), the further options for deterministic encoding (§4.2.2, §4.2.3), and
everything else under "Out of scope" in [the scope record](0001-scope.md).
