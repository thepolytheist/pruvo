# W3C conformance suite: verdicts, outputs and reference parsers

The W3C XML Conformance Test Suite (`xmlts20130923`, pinned in `PINS.md`) run through the
verified checkers (plan §5.1): verdicts, and for accepted `valid` and `invalid` tests with an
output file, the canonical form (decision 0013).

Run it with:

```bash
scripts/fetch-xmlts.sh
python3 oracle/spike/xmlts_run.py          # add --list to print every disagreement
```

The runner, `oracle/spike/xmlts_run.py`, reads `oracle/xmlts/xmlconf.xml` and the catalogs it
includes. Its docstring gives the rules for scope, decoding and the internal subset. Pruvo's
verdict is `oracle/examples/suite_check.rs`: the checker of the whole spec,
`interp::outcome::document_result` with `DEFAULT_BUDGET` (`outcome::spec_document_result`: the
XML 1.0 rules, the expansion budget, the namespace name rules, `OUT-OF-SCOPE-UNREAD-ENTITY`, the
budget over the tree and the namespace constraints).

For a non-validating processor (plan §5.1 step 2):

- `not-wf` must be rejected;
- `valid` and `invalid` must be accepted, since validity is out of scope;
- `error` may go either way, and the verdict is only recorded.

## Results (2026-12-07, through `document_result`)

2,585 tests. 1,727 compared; 858 out of scope and not compared:

| Out of scope | Tests | Why |
|---|---|---|
| other editions | 310 | `EDITION` does not include 5: the test's verdict changed in the Fifth Edition |
| XML 1.1 | 274 | `RECOMMENDATION` XML1.1 or NS1.1, or `VERSION` without 1.0 |
| external entities | 265 | `ENTITIES` is not `none`: a processor that does not read them may give either verdict |
| other encodings | 9 | an encoding declaration other than UTF-8 or UTF-16 |

| Catalogs | Type | Agree | Disagree |
|---|---|---|---|
| XML 1.0 | not-wf | 916 | 3 ([ledger 0026](../ledger/0026.md)) |
| XML 1.0 | valid | 588 | 6 ([ledger 0031](../ledger/0031.md)) |
| XML 1.0 | invalid | 155 | 3 (2: [ledger 0031](../ledger/0031.md); 1: [ledger 0032](../ledger/0032.md)) |
| Namespaces 1.0 | not-wf | 24 | 0 |
| Namespaces 1.0 | valid | 7 | 0 |
| Namespaces 1.0 | invalid | 17 | 0 |

`error` tests: 7 accepted, 1 rejected (recorded, not compared).

Every disagreement is in the ledger:

- **[0026](../ledger/0026.md), 3 tests:** the encoding declaration does not match the encoding
  of the bytes (§4.3.3). The spec starts from characters, so it has no encoding layer yet.
- **[0031](../ledger/0031.md), 8 tests:** names with a colon that XML 1.0 allows break the
  namespace rules. Pruvo is namespace-aware by design (plan §2), as libxml2 is by default.
- **[0032](../ledger/0032.md), 1 test:** an undeclared entity that is only a validity error has
  no replacement text, so it is rejected as out of scope (`OUT-OF-SCOPE-UNREAD-ENTITY`, decision
  0012).

## Outputs (2026-12-07)

For an accepted `valid` or `invalid` test with an output file (`OUTPUT`), the spec's canonical
form (`canonical::canonical`, written by `interp::canonical::canonical_x`; decision 0013) must
equal the output file. 262 tests in scope have one; 261 are accepted and compared. The other,
`valid-sa-012`, is rejected (ledger 0031).

| Output file | Agree | Disagree |
|---|---|---|
| first form | 248 | 0 |
| second form, its `<!DOCTYPE` removed (decision 0013, point 4) | 12 | 0 |
| second form, less the known difference of [ledger 0033](../ledger/0033.md) | 1 | 0 |

- **[0033](../ledger/0033.md), 1 test:** `ibm-valid-P29-ibm29v01.xml` has a PI in its internal
  subset. Clark's form writes it; the model, after Infoset §2.1, has no PIs from the DTD. The runner
  lists that one PI in `KNOWN_OUTPUT`, removes it from the expected output, and compares the rest
  exactly: the rest agrees.

Ledger entries [0034](../ledger/0034.md) and [0035](../ledger/0035.md) are not suite differences:
they record that a CR from `&#13;` in an entity's replacement text is written as LF by expat in PI
data, and by libxml2 in text and PI data. The spec keeps the CR, as the suite's `valid-sa-068`
does for text.

## Against the reference parsers (2026-12-07)

`oracle/spike/canon_diff.py` gives each in-scope test's document to the spec and to libxml2,
expat and Xerces-C through their `pruvo-canon` programs (plan §5.2, step 1), and compares
verdicts and, where all accept, canonical forms. Of 1,727 documents (the tests in scope, as
above), 1,711 agree four ways. The 16 others:

| Pattern (spec, libxml2, expat, Xerces-C) | Tests | Why |
|---|---|---|
| reject, reject, reject, accept | 5 | Xerces-C accepts a malformed `VersionNum` ([0036](../ledger/0036.md), 3) and misses two namespace constraints ([0037](../ledger/0037.md), 2) |
| libxml2's form differs | 4 | a CR from an entity becomes LF ([0035](../ledger/0035.md), `valid-sa-068`); CR LF in an entity value counted twice ([0039](../ledger/0039.md)); `xmlns:xml` dropped ([0040](../ledger/0040.md), 2) |
| Xerces-C's form differs | 2 | tokenized attribute values normalized differently ([0038](../ledger/0038.md)) |
| libxml2 alone rejects | 2 | a repeated ID reported as an error without validating ([0041](../ledger/0041.md)); `uri01`, an `error` test |
| spec and libxml2 reject, expat and Xerces-C accept | 1 | `rmt-e3e-13` ([0032](../ledger/0032.md)) |
| spec and Xerces-C accept, libxml2 and expat reject | 1 | `rmt-e2e-61`: the encoding declaration is not checked against the bytes ([0026](../ledger/0026.md)) |
| spec and libxml2 accept, expat and Xerces-C reject | 1 | `hst-lhs-008`, likewise ([0026](../ledger/0026.md)) |

In no case does the spec disagree with all three parsers. Where the spec disagrees with a
reference parser, the W3C text and, where there is one, the suite's expectation agree with the
spec, with two exceptions already in the ledger: the encoding layer the spec does not yet have
(0026) and an unread entity the spec rejects as out of scope (0032). `error` tests allow either
verdict and have no ledger entry.

## Differential fuzzing (2026-12-07)

`fuzz/grammar/run.py --seed 7 --count 2000` (plan §5.2): 2,000 generated documents, 1,939 of
which agree four ways. The 61 others minimize into 38 clusters, each traced to one entry:

| Entry | Class | Clusters | What |
|---|---|---|---|
| [0042](../ledger/0042.md) | SPEC-BUG | 1 | Element Type Match not checked in an entity's replacement text |
| [0043](../ledger/0043.md) | CONFIG | 7 | libxml2: a namespace name that is not a URI reference |
| [0044](../ledger/0044.md) | CONFIG | 6 | libxml2: an undeclared parameter-entity reference, with substitution on |
| [0046](../ledger/0046.md) | STD-AMBIGUITY | 2 | Entity Declared before the first parameter-entity reference |
| [0047](../ledger/0047.md) | IMPL-BUG:expat | 3 | Legal Character after an unread parameter entity (as [0023](../ledger/0023.md)) |
| [0048](../ledger/0048.md) | IMPL-BUG:xerces-c | 2 | attribute-list declarations after an unread parameter entity |
| [0032](../ledger/0032.md) | OUT-OF-SCOPE | 9 | an undeclared entity that is only a validity error |
| [0037](../ledger/0037.md) | IMPL-BUG:xerces-c | 4 | `xmlns` as an element prefix |
| [0036](../ledger/0036.md) | IMPL-BUG:xerces-c | 2 | a malformed `VersionNum` |
| [0040](../ledger/0040.md) | IMPL-BUG:libxml2 | 2 | `xmlns:xml` dropped from the tree |

An earlier run of the same seed also found [0045](../ledger/0045.md) (CONFIG: libxml2 checks
`xml:id`). No timeouts or crashes, and no document over the spec's expansion budget. The one
`SPEC-BUG` is the first the fuzzer has found. Its fix, a spec change in its own PR, is
[thepolytheist/pruvo#119](https://github.com/thepolytheist/pruvo/pull/119). The same seed after the fix:
1,940 documents agree and the 60 others minimize into 37 clusters. The 0042 cluster is gone and
the others are unchanged. The W3C suite run is unchanged by the fix.

## Rule coverage (2026-12-07)

Gate G2 (plan §5.3) asks that every rule ID be exercised at least once. The runner lists each rule
ID of `spec/src/rules.rs` with the number of tests in scope whose verdict names it: 19 of 23.

| Rule ID | Tests | Rule ID | Tests |
|---|---|---|---|
| `P-1-DOCUMENT` | 839 | `WFC-NO-RECURSION` | 6 |
| `WFC-LEGAL-CHARACTER` | 15 | `WFC-PES-IN-INTERNAL-SUBSET` | 5 |
| `WFC-ENTITY-DECLARED` | 10 | `WFC-UNIQUE-ATT-SPEC` | 5 |
| `P-43-CONTENT` | 10 | `NSC-ATTRIBUTES-UNIQUE` | 5 |
| `NS-P-7-QNAME` | 10 | `NS-P-4-NCNAME` | 5 |
| `NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES` | 8 | `WFC-PARSED-ENTITY` | 4 |
| `WFC-NO-EXTERNAL-ENTITY-REFERENCES` | 3 | `WFC-NO-LT-IN-ATTRIBUTE-VALUES` | 3 |
| `WFC-ELEMENT-TYPE-MATCH` | 2 | `NSC-PREFIX-DECLARED` | 2 |
| `P-10-ATTVALUE` | 1 | `NSC-NO-PREFIX-UNDECLARING` | 1 |
| `OUT-OF-SCOPE-UNREAD-ENTITY` | 1 | | |

Not named by any test in scope:

- **`P-39-ELEMENT`, `P-66-CHARREF`, `P-28B-INTSUBSET`:** the rule IDs of component checkers (an
  element, a character reference, an internal subset). The whole-document outcome checks [1]
  first, so a document that breaks one of these productions is rejected as `P-1-DOCUMENT`; they
  are exercised by `spec/tests` through their own checkers.
- **`WFC-PE-BETWEEN-DECLARATIONS`:** a whole-document verdict (`spec_expansion_result`): an
  internal parameter entity referenced between declarations whose replacement text is not whole
  declarations. No test in scope breaks it first. `spec/tests/expansion.rs` and
  `spec/tests/params.rs` exercise it; the differential fuzzer (plan §5.2) is to reach it against
  the reference parsers.

The namespace `not-wf` tests of [ledger 0027](../ledger/0027.md) now all agree. Every test in scope
that should be accepted and is rejected is in ledger 0031 or 0032.
