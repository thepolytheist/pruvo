# 0014: The encoding layer

- **Status:** Accepted (#121). Implemented: 2a (#122), detection and decoding (points 2 and 3),
  in `formats/xml/spec/src/encoding.rs` and `formats/xml/spec/src/interp/encoding.rs`; 2b (#123), the declared encoding,
  agreement, the rule IDs and `spec_bytes_result` (points 1 and 4 to 8); PR 3, the harness reading
  bytes (point 9), with the results in `formats/xml/docs/conformance.md`. Ledger 0026 is closed.
- **Date:** 2026-12-07
- **Plan step:** Phase 1 (plan §4), v1 scope (plan §2): "Encodings: UTF-8 and UTF-16 (with BOM /
  declaration detection). Others rejected with a defined error." Closes [ledger 0026](../ledger/0026.md).

## Context

The spec starts from characters: `outcome::spec_document_result(s: Seq<u32>, b)`. A document
is bytes, and nothing in the spec turns bytes into characters. The W3C suite run
(`formats/xml/oracle/spike/xmlts_run.py`) decodes each document itself, in Python: a byte order mark, else
UTF-8, with the encoding declaration read by a regular expression only to set aside other
encodings. So:

- three suite documents whose declaration contradicts their bytes are accepted (ledger 0026:
  `rmt-e2e-61`, `hst-lhs-007`, `hst-lhs-008`);
- 15 documents with byte sequences that are not UTF-8 (UTF-8-encoded surrogates, for example)
  are rejected by the harness, not by the spec, with no rule ID (verdict `ENCODING`);
- 9 documents are left out of the run as "other encodings". Eight of them declare a name that
  only looks like another encoding: they are not-wf for other reasons, such as `<?xml
  encoding="ASCII" ?>` with no version (`ibm23n01`–`n05`), or `encoding="_UTF-8"`
  (`ibm81n01`–`n04`).

XML 1.0 (Fifth Edition) §4.3.3 makes four situations fatal errors:

1. an entity "determined ... to be in a certain encoding but contains byte sequences that are not
   legal in that encoding";
2. an entity with no encoding declaration whose content "is not legal UTF-8 or UTF-16";
3. "an entity including an encoding declaration to be presented to the XML processor in an
   encoding other than that named in the declaration";
4. "an entity with an encoding that it is unable to process".

§4.3.3 also says "Entities encoded in UTF-16 MUST ... begin with the Byte Order Mark",
"XML processors SHOULD match character encoding names in a case-insensitive way", and that the
byte order mark is not part of the document's characters. Appendix F (non-normative) describes
autodetection.

## What the reference parsers do (libxml2 2.15.4, expat 2.11.0, Xerces-C 3.3.0)

Probed with `pruvo-canon` in the pinned images:

| Bytes | libxml2 | expat | Xerces-C |
|---|---|---|---|
| UTF-16BE BOM, `encoding='UTF-16BE'` (or LE, LE) | accept | accept | accept |
| UTF-16BE BOM, `encoding='utf-16'` | accept | accept | accept |
| UTF-16BE, no BOM, `encoding='UTF-16BE'` | accept | accept | accept |
| UTF-16BE, no BOM, no declaration (`<x/>`) | reject | accept | reject |
| ASCII bytes, `encoding='US-ASCII'` | accept | accept | accept |
| Latin-1 bytes, `encoding='ISO-8859-1'` | accept | accept | accept |
| ASCII bytes, `encoding='UTF8'` | accept | reject ("unknown encoding") | accept |
| two UTF-8 BOMs | reject | reject | reject |
| overlong UTF-8 (`C0 AF`), truncated UTF-8, a lone surrogate in UTF-16 | reject | reject | reject |
| UTF-16 with an odd number of bytes | reject | reject | accept |
| `encoding='UTF-16'` on UTF-8 bytes, an illegal byte later | reject | reject ("encoding specified in XML declaration is incorrect") | reject |

All three read more encodings than v1 does, and all three accept a UTF-16 BOM with a
byte-order-specific name. Ledger 0026 records their verdicts on the three suite documents.

## Decision (proposed)

**1. A layer of new spec items, from bytes to characters.** New items in `formats/xml/spec/src/encoding.rs`
(which already holds [80] and [81]); no existing definition changes. On top:

```text
spec_bytes_result(x: Seq<u8>, b: Budget) -> Outcome
  = match bytes_chars(x) {
      Err(rule) => NotWellFormed(rule),
      Ok(s)     => spec_document_result(s, b),
    }
```

`spec_document_result` and everything under it are unchanged. So are the theorem statements
over characters (T4a and the others); a statement over bytes, when the parser needs one, is a
separate decision.

**2. Detection: the byte order mark, then appendix F's signatures of `<?`.** By the first bytes:

| First bytes | Detected | Mark dropped |
|---|---|---|
| `00 00 FE FF`, `FF FE 00 00`, `00 00 FF FE`, `FE FF 00 00` (UCS-4 marks) | an encoding v1 does not read | (none) |
| `EF BB BF` | UTF-8 | yes |
| `FE FF` | UTF-16, big-endian | yes |
| `FF FE` | UTF-16, little-endian | yes |
| `00 3C 00 3F` | UTF-16BE, no mark | (none) |
| `3C 00 3F 00` | UTF-16LE, no mark | (none) |
| `00 00 00 3C`, `3C 00 00 00`, `00 00 3C 00`, `00 3C 00 00` (UCS-4), `4C 6F A7 94` (EBCDIC) | an encoding v1 does not read | (none) |
| anything else | UTF-8 | (none) |

The rows are tried in order, so the four-byte UCS-4 marks come before the two-byte UTF-16 marks
that begin two of them (`FF FE 00 00` as UTF-16LE would be a mark and then U+0000, which no
document may contain). A mark is not a character of the document (§4.3.3), so it is dropped. Without a mark and without
one of these signatures the document is UTF-8: §4.3.3 requires an entity with no encoding
declaration to be UTF-8 or UTF-16, and UTF-16 to begin with the mark. The signatures of
appendix F (non-normative) are what "declaration detection" in the plan's v1 scope reads: a
document in UTF-16BE or UTF-16LE without a mark is in scope, but only with a declaration that
names it (point 5). UCS-4 and EBCDIC are recognized only to be rejected by name, with
`OUT-OF-SCOPE-ENCODING`, rather than read as UTF-8 and rejected for their `00` bytes or, for
EBCDIC, its byte `A7`.

**3. Decoding as Unicode defines it.** `utf8_decode` reads the well-formed UTF-8 byte sequences
of Unicode §3.9, Table 3-7 (RFC 3629): no overlong forms, no encoded surrogates
(`ED A0..BF ..`), nothing above U+10FFFF, no truncated sequence. `utf16_decode` reads code units
in the detected byte order, joins each high surrogate with a following low surrogate, and
rejects a lone surrogate or an odd number of bytes. Each is a function on prefixes: it returns
the characters decoded before the first illegal sequence, and whether the whole input was
legal. Noncharacters such as U+FFFE decode; the grammar's `Char` rejects them later, as it does
now.

**4. The declared encoding.** It is the `EncName` of the XML declaration, if the decoded
characters before the first illegal sequence start with a match of [23] `XMLDecl`
(`prolog::p_xml_decl`), and nothing otherwise. A declaration is ASCII and ends at its first `?>`,
so that prefix is unique. A malformed declaration (no version, `encoding="_UTF-8"`) declares
nothing here; the document grammar rejects it as it does now.

**5. Agreement.** Names are compared with ASCII case folded. With `D` the declared name:

- UCS-4 or EBCDIC detected (point 2): an encoding v1 does not read (fatal error 4), whatever the
  declaration;
- UTF-16BE or UTF-16LE detected without a mark: `D` must be `UTF-16BE` or `UTF-16LE`
  respectively. No declaration, or a name v1 reads (`UTF-8`, `UTF-16`, the other byte order),
  is a mismatch (fatal error 3: these bytes are not UTF-16, which needs the mark, nor UTF-8).
  Any other name, such as `ISO-10646-UCS-2`, whose documents begin with the same bytes, is an
  encoding v1 does not read (fatal error 4);
- otherwise, no declaration: no constraint;
- `D` is `UTF-8`: the detected encoding must be UTF-8;
- `D` is `UTF-16`: the detected encoding must be UTF-16, that is, the document starts with a
  UTF-16 mark;
- `D` is `UTF-16BE` or `UTF-16LE`, and the detection of point 2 did not find that encoding
  without a mark: a mismatch (fatal error 3), since v1 reads these names but the bytes are in
  another encoding;
- any other `D`, with a byte order mark: the mark determined the encoding and `D` names another,
  a mismatch (fatal error 3);
- any other `D`, without a mark: an encoding v1 does not read (fatal error 4).

**6. Three new rule IDs**, appended to `Rule`:

| Rule ID | §4.3.3 fatal error | When |
|---|---|---|
| `OUT-OF-SCOPE-ENCODING` | 4 | point 5: UCS-4 or EBCDIC, or another name without a mark |
| `ENC-DECLARATION-MISMATCH` | 3 | point 5, the mismatches |
| `ENC-ILLEGAL-BYTE-SEQUENCE` | 1 and 2 | the bytes after the mark do not decode |

`OUT-OF-SCOPE-ENCODING` is a `NotWellFormed` rule, as `OUT-OF-SCOPE-UNREAD-ENTITY` is
(decision 0012, point 5). This keeps the existing `Outcome`.

*Amended by [decision 0031](0031-unsupported-outcome.md):* its outcome is now
`Unsupported(OUT-OF-SCOPE-ENCODING)`. The other two stay `NotWellFormed`.

**7. Order.** The declaration is checked first (`OUT-OF-SCOPE-ENCODING`, then
`ENC-DECLARATION-MISMATCH`), then the bytes (`ENC-ILLEGAL-BYTE-SEQUENCE`), then
`spec_document_result`. A Latin-1 document is then reported as an encoding v1 does not read,
not as illegal UTF-8. A UTF-8 document declared `UTF-16` is reported as a mismatch even if it
also has an illegal byte later, as expat reports it.

**8. The checker.** `interp/encoding.rs`: `bytes_chars_x(&[u8])` with `ensures r ==
bytes_chars(x@)`, and `bytes_result(&[u8])`, which composes it with
`interp::outcome::document_result`, with `ensures` equal to `spec_bytes_result`. Linear loops over
the bytes; no new proof technique.

**9. The harness reads bytes.** `formats/xml/oracle/examples/suite_check.rs` takes each document as hex
bytes, and `xmlts_run.py`, `canon_diff.py` and `formats/xml/fuzz/grammar/workers.py` pass the bytes
unchanged. The Python `decode` and the "other encodings" category go. A rejection the harness
used to make itself (`ENCODING`) becomes a spec verdict with a rule ID.

## Expected effect on the W3C suite run

Modelled in Python over the in-scope tests, before any code:

| Tests | Now | With this layer |
|---|---|---|
| `rmt-e2e-61`, `hst-lhs-007`, `hst-lhs-008` (not-wf; ledger 0026) | accepted | `ENC-DECLARATION-MISMATCH` |
| 15 not-wf tests (`not-wf-sa-168`–`170`, `ibm02n30`, `ibm02n31`, `rmt-e2e-27`, `ibm04n21`–`24`, `ibm04an21`–`24`, `hst-lhs-009`) | rejected by the harness (`ENCODING`) | `ENC-ILLEGAL-BYTE-SEQUENCE` |
| 8 not-wf tests set aside as "other encodings" (`ibm23n01`–`03`, `n05`, `ibm81n01`–`04`) | not run | run; expected rejected by the grammar (malformed declarations) |
| `rmt-ns10-006` (`error`, declared `iso-8859-1`) | not run | `OUT-OF-SCOPE-ENCODING` |

Every other test is decoded exactly as now. The three ledger-0026 disagreements become
agreements with the suite, and 0026 can be closed. libxml2's and expat's verdicts on those three
(ledger 0026, Results) then get their own entries.

## Alternatives considered

- **Keep decoding in the harness.** Then the rejections above have no rule ID, and the trusted
  artifact does not say which bytes are a document. The plan puts encodings in v1's scope.
- **Byte order marks only, everything else as UTF-8.** Simpler, but a document in UTF-16BE
  without a mark, with a declaration that names it, is legal XML (the mark is required of
  `UTF-16`, not of `UTF-16BE`), all three parsers read it, and the plan's scope says
  "declaration detection". Read as UTF-8 it fails on its `00` bytes, with a rule that does not
  name the cause.
- **Read UCS-4 too.** v1's scope is UTF-8 and UTF-16.
- **Accept the names of encodings that are subsets of UTF-8** (`US-ASCII`) when the bytes are
  ASCII. All three parsers do. It widens v1's scope past the plan; it can be added later as a
  new item without changing these.
- **Decode first, then check the declaration.** Simpler to state, but a Latin-1 document is then
  reported as illegal UTF-8, and a mismatch is hidden behind any later bad byte.

## Points to check in review

- **A UTF-16 mark with `UTF-16BE` or `UTF-16LE` declared** (point 5). All three parsers accept
  it. The proposal calls it a mismatch: under RFC 2781 those names mean no mark, so `FE FF`
  would be the character U+FEFF before `<?xml`, which [22] does not allow. The alternative is to
  accept the name that matches the mark's byte order.
- **UTF-16 without a mark** (points 2 and 5). In scope only with a declaration that names
  `UTF-16BE` or `UTF-16LE` to match the signature, as all three parsers read it. A mark-less
  UTF-16 document is detected only when it starts with `<?`: with a PI first and no
  declaration, the proposal calls it a mismatch. One that starts with an element, such as
  `<x/>` (`00 3C 00 78`, the table's row without a declaration: expat reads it, libxml2 and
  Xerces-C reject it), matches no signature and is read as UTF-8, so the grammar rejects it on
  its `00` bytes. The alternative is to leave mark-less UTF-16 out of v1 and reject it as
  `OUT-OF-SCOPE-ENCODING`.
- **UCS-4 and EBCDIC signatures** (point 2), recognized only to be rejected as
  `OUT-OF-SCOPE-ENCODING`. Without them, UCS-4 would fail on its `00` bytes through the grammar,
  and EBCDIC as `ENC-ILLEGAL-BYTE-SEQUENCE` (its byte `A7` is a stray UTF-8 continuation byte).
- **The rule ID names** (point 6), in particular `ENC-` as a new prefix for §4.3.3's fatal errors.
- **`OUT-OF-SCOPE-ENCODING` as `NotWellFormed`** (point 6), as for `OUT-OF-SCOPE-UNREAD-ENTITY`.

## The PRs

1. This record.
2. The definitions of points 1 to 7 and the three rule IDs, with the checker of point 8 and its
   proofs: new items only. In two parts: 2a, points 2 and 3; 2b, points 1 and 4 to 8. With `formats/xml/spec/tests` cases for each rule and the table above's probes, and
   `formats/xml/docs/traceability.md` rows.
3. The harness (point 9): `suite_check`, `xmlts_run.py`, `canon_diff.py` and the fuzzer read
   bytes; `formats/xml/docs/conformance.md` and ledger 0026 updated with the new run.
