# W3C conformance suite: verdicts, outputs and reference parsers

The W3C XML Conformance Test Suite (`xmlts20130923`, pinned in `PINS.md`) run through the
verified checkers (plan §5.1): verdicts, and for accepted `valid` and `invalid` tests with an
output file, the canonical form (decision 0013).

Run it with:

```bash
scripts/fetch-xmlts.sh
python3 formats/xml/oracle/spike/xmlts_run.py          # add --list to print every disagreement
```

The runner, `formats/xml/oracle/spike/xmlts_run.py`, reads `formats/xml/oracle/xmlts/xmlconf.xml` and the catalogs it
includes. Its docstring gives the rules for scope. Each document goes to the spec as its bytes.
Pruvo's verdict is `formats/xml/oracle/examples/suite_check.rs`: the checker of the whole spec from bytes,
`interp::outcome::bytes_result` with `DEFAULT_BUDGET` (`outcome::spec_bytes_result`: the encoding
layer of decision 0014, then the XML 1.0 rules, the expansion budget, the namespace name rules,
`OUT-OF-SCOPE-UNREAD-ENTITY`, the budget over the tree and the namespace constraints).

For a non-validating processor (plan §5.1 step 2):

- `not-wf` must be rejected;
- `valid` and `invalid` must be accepted, since validity is out of scope;
- `error` may go either way, and the verdict is only recorded.

A document that stops at something v1 does not read is `Unsupported` ([decision
0031](0031-unsupported-outcome.md)): no verdict, so it counts as neither agreement nor
disagreement, whatever the type of its test.

## Results (2026-12-27, through `bytes_result`)

2,585 tests. 1,736 compared; 849 out of scope and not compared:

| Out of scope | Tests | Why |
|---|---|---|
| other editions | 310 | `EDITION` does not include 5: the test's verdict changed in the Fifth Edition |
| XML 1.1 | 274 | `RECOMMENDATION` XML1.1 or NS1.1, or `VERSION` without 1.0 |
| external entities | 265 | `ENTITIES` is not `none`: a processor that does not read them may give either verdict |

| Catalogs | Type | Agree | Disagree | Unsupported |
|---|---|---|---|---|
| XML 1.0 | not-wf | 927 | 0 | 0 |
| XML 1.0 | valid | 588 | 6 ([ledger 0031](../ledger/0031.md)) | 0 |
| XML 1.0 | invalid | 155 | 2 ([ledger 0031](../ledger/0031.md)) | 1 ([ledger 0032](../ledger/0032.md)) |
| Namespaces 1.0 | not-wf | 24 | 0 | 0 |
| Namespaces 1.0 | valid | 7 | 0 | 0 |
| Namespaces 1.0 | invalid | 17 | 0 | 0 |

`error` tests: 8 accepted, none rejected, 1 unsupported (recorded, not compared). The unsupported
one is `rmt-ns10-006`, in ISO-8859-1, which v1 does not read (`OUT-OF-SCOPE-ENCODING`).

Three tests moved since the run of 2026-12-08. `rmt-e3e-13` was a disagreement and `rmt-ns10-006` a
rejection, and both are now unsupported ([ledger 0067](../ledger/0067.md)).
`ibm-not-wf-P69-ibm69n05`, an `error` test, was rejected and is now accepted: an undeclared
parameter entity in a standalone document is not a well-formedness error ([ledger
0063](../ledger/0063.md)).

Before the encoding layer (decision 0014), the runner decoded documents itself and set aside 9
in other encodings. Those 9 are now run: 8 not-wf tests with malformed declarations, rejected by
the grammar, and `rmt-ns10-006`, unsupported. The 3 not-wf tests of [ledger 0026](../ledger/0026.md), whose
encoding declarations contradict their bytes, are now rejected as `ENC-DECLARATION-MISMATCH`, and
15 not-wf tests with bytes that do not decode, which the runner used to reject itself, are
rejected as `ENC-ILLEGAL-BYTE-SEQUENCE`.

Every disagreement is in the ledger:

- **[0031](../ledger/0031.md), 8 tests:** names with a colon that XML 1.0 allows break the
  namespace rules. Pruvo is namespace-aware by design (plan §2), as libxml2 is by default.

The unsupported `invalid` test, `rmt-e3e-13`, is in the ledger too: an undeclared entity that is
only a validity error has no replacement text, so v1 stops there (`OUT-OF-SCOPE-UNREAD-ENTITY`,
decision 0012, [ledger 0032](../ledger/0032.md)).

## Outputs (2026-12-27)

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

## Against the reference parsers (2026-12-27)

`formats/xml/oracle/spike/canon_diff.py` gives each in-scope test's bytes to the spec and to libxml2,
expat and Xerces-C through their `pruvo-canon` programs (plan §5.2, step 1), and compares
verdicts and, where all accept, canonical forms. Of 1,736 documents (the tests in scope, as
above), 1,717 agree four ways, 17 disagree, and the spec gives no verdict on 2. Those 19:

| Pattern (spec, libxml2, expat, Xerces-C) | Tests | Why |
|---|---|---|
| reject, reject, reject, accept | 6 | Xerces-C accepts a malformed `VersionNum` ([0036](../ledger/0036.md), 3), misses two namespace constraints ([0037](../ledger/0037.md), 2), and accepts `rmt-e2e-61`, UTF-8 bytes declared UTF-16 ([0049](../ledger/0049.md)) |
| libxml2's form differs | 4 | a CR from an entity becomes LF ([0035](../ledger/0035.md), `valid-sa-068`); CR LF in an entity value counted twice ([0039](../ledger/0039.md)); `xmlns:xml` dropped ([0040](../ledger/0040.md), 2) |
| Xerces-C's form differs | 2 | tokenized attribute values normalized differently ([0038](../ledger/0038.md)) |
| libxml2 alone rejects | 2 | a repeated ID reported as an error without validating ([0041](../ledger/0041.md)); `uri01`, an `error` test |
| spec unsupported (no verdict), libxml2 rejects, expat and Xerces-C accept | 2 | `rmt-e3e-13` ([0032](../ledger/0032.md)); `rmt-ns10-006`, an `error` test in ISO-8859-1 |
| spec alone accepts | 1 | `ibm-not-wf-P69-ibm69n05`, an `error` test: an undeclared parameter-entity reference in a standalone document ([0063](../ledger/0063.md), [0065](../ledger/0065.md)) |
| spec alone rejects | 1 | `hst-lhs-007`: a UTF-8 byte order mark with `iso-8859-1` declared, a fatal error of §4.3.3 that libxml2 only warns about ([0050](../ledger/0050.md)) and expat and Xerces-C accept ([0051](../ledger/0051.md), [0049](../ledger/0049.md)) |
| libxml2 alone accepts | 1 | `hst-lhs-008`: a UTF-16BE byte order mark with `utf-8` declared, a warning for libxml2 ([0050](../ledger/0050.md)) |

The spec disagrees with all three parsers on two tests: `hst-lhs-007`, which the suite expects to be
rejected, as the spec does, and `ibm-not-wf-P69-ibm69n05`, where the suite allows either verdict.
Where the spec disagrees with a reference parser, the W3C text and, where there is one, the suite's
expectation agree with the spec. An `error` test allows either verdict, so a difference on one is
not a suite disagreement; `uri01` has no ledger entry for that reason.

## Differential fuzzing (2026-12-07)

`formats/xml/fuzz/grammar/run.py --seed 7 --count 2000` (plan §5.2): 2,000 generated documents, 1,939 of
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

## Mutation fuzzing (2026-12-08)

`formats/xml/fuzz/mutation` (plan §5.2): libFuzzer over `bytes_result`, seeded with the W3C suite's 1,723
distinct in-scope documents, of which `seed.py --limit 1` keeps the 1,684 the checker decides in
under a second. One hour in fork mode, three workers: 397,000 runs, no crash, no timeout at 10 s,
no out-of-memory, and coverage from 113,152 to 115,440 points. The corpus grew to 6,379 inputs.
Replayed through `formats/xml/fuzz/grammar/run.py --corpus`, 6,345 agree four ways; the 34 others minimize
into 23 clusters, each traced to one entry:

| Entry | Class | Clusters | What |
|---|---|---|---|
| [0052](../ledger/0052.md) | IMPL-BUG:xerces-c | 3 | a NUL byte after the document element ends the input |
| [0053](../ledger/0053.md) | IMPL-BUG:libxml2 | 1 | UTF-16 without a mark, declared as another encoding |
| [0054](../ledger/0054.md) | CONFIG | 1 | libxml2: a fragment identifier in a system identifier |
| [0055](../ledger/0055.md) | OUT-OF-SCOPE | 1 | a declared `iso-8859-1`, which expat and Xerces-C read |
| [0043](../ledger/0043.md) | CONFIG | 3 | libxml2: a namespace name that is not a URI reference |
| [0040](../ledger/0040.md) | IMPL-BUG:libxml2 | 2 | `xmlns:xml` dropped from the tree |
| [0036](../ledger/0036.md) | IMPL-BUG:xerces-c | 2 | a malformed `VersionNum` |
| [0037](../ledger/0037.md) | IMPL-BUG:xerces-c | 2 | `xmlns` as an element prefix; namespace names equal after normalization |
| [0049](../ledger/0049.md), [0050](../ledger/0050.md), [0051](../ledger/0051.md) | IMPL-BUG | 2 | an encoding declaration that contradicts the bytes |
| [0032](../ledger/0032.md) | OUT-OF-SCOPE | 1 | an undeclared entity that is only a validity error |
| [0035](../ledger/0035.md) | IMPL-BUG:libxml2 | 1 | a CR from a character reference written as LF |
| [0038](../ledger/0038.md) | IMPL-BUG:xerces-c | 1 | a tab from `&#9;` in a tokenized value |
| [0039](../ledger/0039.md) | IMPL-BUG:libxml2 | 1 | a CR LF in an entity value as two spaces |
| [0041](../ledger/0041.md) | CONFIG | 1 | libxml2: a repeated ID value |
| [0044](../ledger/0044.md) | CONFIG | 1 | libxml2: an undeclared parameter-entity reference |

No `SPEC-BUG`. The 39 seeds set aside were a performance finding, not a disagreement: the
checker built its table of content particles ([48]) over the whole input, to a depth of one more
than the number of `(` in it, so `ibm54v01.xml` (1,857 bytes) took 388 s under libFuzzer. The
tables are now built window by window between `>`s (decision 0004, follow-up on windows), and
11 seeds take over a second. The tree's attribute lookups now read the DTD once per document
rather than once per attribute, and `PrefixedName` is matched in one pass (`ends_cat_sep`), so
those 11 take 1 to 24 s; `ibm05v04.xml` (7,755 bytes), which took three minutes, takes the 24.
What remains is the matcher's quadratic cost on long runs of name characters. The verdicts are
unaffected: the W3C suite run gives the same results, in half the time.

## Mutation fuzzing, second campaign (2026-12-09 to 2026-12-10)

The same target and settings as the first campaign, resumed from its corpus, in chunks: a 6-hour
run that a restart of the container stopped after about five minutes, then four runs of about
6,920 s each that ran to their end (`formats/xml/fuzz/README.md`, *Known limits*). The four: 1,737,000 runs in
fork mode with three workers, about 23 CPU-hours, no crash, no timeout at 10 s, no
out-of-memory. The corpus grew from 6,379 to 16,324 inputs. Replayed through
`formats/xml/fuzz/grammar/run.py --corpus`, 15,710 agree four ways; the 614 others minimize into 42 clusters.
32 repeat entries already in the ledger:

| Entry | Class | Clusters | What |
|---|---|---|---|
| [0044](../ledger/0044.md) | CONFIG | 5 | libxml2: an undeclared parameter-entity reference |
| [0043](../ledger/0043.md) | CONFIG | 5 | libxml2: a namespace name that is not a URI reference |
| [0052](../ledger/0052.md) | IMPL-BUG:xerces-c | 3 | a NUL byte after the document element ends the input |
| [0036](../ledger/0036.md) | IMPL-BUG:xerces-c | 2 | a malformed `VersionNum` |
| [0037](../ledger/0037.md) | IMPL-BUG:xerces-c | 2 | `xmlns` as an element prefix; namespace names equal after normalization |
| [0040](../ledger/0040.md) | IMPL-BUG:libxml2 | 2 | `xmlns:xml` dropped from the tree |
| [0049](../ledger/0049.md), [0050](../ledger/0050.md), [0051](../ledger/0051.md), [0053](../ledger/0053.md) | IMPL-BUG | 3 | an encoding declaration that contradicts the bytes |
| [0023](../ledger/0023.md) | IMPL-BUG:expat | 1 | a declaration after an unread parameter entity left unchecked, here for PEs in Internal Subset |
| [0032](../ledger/0032.md) | OUT-OF-SCOPE | 2 | an undeclared entity that is only a validity error, in content or in a default value read from a parameter entity |
| [0035](../ledger/0035.md) | IMPL-BUG:libxml2 | 1 | a CR from a character reference written as LF |
| [0038](../ledger/0038.md) | IMPL-BUG:xerces-c | 2 | a tab from `&#9;` in a tokenized value; an enumerated value not normalized |
| [0039](../ledger/0039.md) | IMPL-BUG:libxml2 | 1 | a CR LF in an entity value as two spaces |
| [0041](../ledger/0041.md) | CONFIG | 1 | libxml2: a repeated ID value |
| [0054](../ledger/0054.md) | CONFIG | 1 | libxml2: a fragment identifier in a system identifier |
| [0055](../ledger/0055.md) | OUT-OF-SCOPE | 1 | a declared `iso-8859-1`, which expat and Xerces-C read |

The other 10 clusters are new. Nine are one finding seen by three parsers: names in the DTD that
are `Name`s but not `QName`s, which Namespaces in XML's productions [16] to [21] reject (decision
0011). The tenth is its counterpart for `NCName`: a colon in a name that refers to an entity or a
notation (§7), here `&:;` in an entity value:

| Entry | Class | Clusters | What |
|---|---|---|---|
| [0056](../ledger/0056.md) | IMPL-BUG:libxml2 | 8 | no `QName` check on the element and attribute names in the DTD |
| [0057](../ledger/0057.md) | IMPL-BUG:xerces-c | 6 | the document type name checked, the names in declarations not |
| [0058](../ledger/0058.md) | IMPL-BUG:expat | 1 | the colons counted, not the `QName` form (`_:2`) |
| [0059](../ledger/0059.md) | IMPL-BUG:libxml2 | 1 | no `NCName` check on references, `NDATA` and `NotationType` names |
| [0060](../ledger/0060.md) | IMPL-BUG:xerces-c | 1 | the same as 0059 |

The clusters overlap: `<!ATTLIST c _:2 …>` is accepted by all three. No `SPEC-BUG`.

The campaign then ran eight more chunks the same way, to 2026-12-10. A container restart stopped
one after 4,261 s. The inputs left in the job directories of the two stopped runs, 2,324, were
merged afterwards with `-merge=1` (`formats/xml/fuzz/README.md`); 8 added coverage. In all, the second
campaign ran 80,794 s: 2,490,833 runs, about 67 CPU-hours; with the first campaign's 3, about 70
CPU-hours, or 2.9 CPU-days. No crash, no timeout at 10 s, no out-of-memory. The corpus ends at
18,689 inputs. In the final replay 17,719 agree four ways; the 970 others minimize into 47
clusters. 44 repeat clusters of earlier replays of this campaign: the 42 above, and two first seen
at 17,484 inputs, `<!DOCTYPE :[…]>` (ledger 0056) and `NOTATION (:)` (ledgers 0059 and 0060).
The other three repeat ledger entries too:

| Entry | Clusters | What |
|---|---|---|
| [0056](../ledger/0056.md), [0057](../ledger/0057.md), [0058](../ledger/0058.md) | 1 | `<!ELEMENT l:. ANY>`: a name in an element declaration that is not a `QName`, accepted by all three |
| [0060](../ledger/0060.md) | 2 | `%:;`: a parameter-entity reference whose name is not an `NCName`, accepted by Xerces-C; the entry now lists this position too |

No `SPEC-BUG`, and no untriaged entry.

## Fuzzing the C entry points (2026-12-22)

`formats/xml/fuzz/mutation`'s target `capi` (decision 0023; plan §7 step 6), under AddressSanitizer and
LeakSanitizer, seeded with the `bytes` corpus (18,689 inputs) twice, once under
`XML_PARSE_NOENT | XML_PARSE_NOCDATA` and once adding `XML_PARSE_DTDATTR` and
`XML_PARSE_NOERROR`: one 1,201 s run, 9,701,912 executions (about 8,000 a second), no crash, no
leak, no failed assertion, no timeout at 10 s. The corpus ended at 5,121 inputs. Each input's
first byte picks the options (`XML_PARSE_RECOVER`, refused, among them), and every node of each
tree was read through the C structs and the six accessors, and freed. To check the target can
fail, a leak (`xmlFreeDoc` not freeing a node's content) and a one-byte heap overflow (a string's
terminating NUL written past its block) were each planted in the shim and found within seconds.

## Rule coverage (2026-12-27)

Gate G2 (plan §5.3) asks that every rule ID be exercised at least once. The runner lists each rule
ID of `formats/xml/spec/src/rules.rs` with the number of tests in scope whose outcome names it: 22 of 26. With
the mutation fuzzer's corpus, every rule ID a whole-document verdict can name has been met against
the reference parsers (23 of 26; the other three are named only by component checkers, below).

| Rule ID | Tests | Rule ID | Tests |
|---|---|---|---|
| `P-1-DOCUMENT` | 847 | `WFC-NO-RECURSION` | 6 |
| `WFC-LEGAL-CHARACTER` | 15 | `WFC-PES-IN-INTERNAL-SUBSET` | 5 |
| `ENC-ILLEGAL-BYTE-SEQUENCE` | 15 | `ENC-DECLARATION-MISMATCH` | 3 |
| `WFC-ENTITY-DECLARED` | 9 | `WFC-UNIQUE-ATT-SPEC` | 5 |
| `P-43-CONTENT` | 10 | `NSC-ATTRIBUTES-UNIQUE` | 5 |
| `NS-P-7-QNAME` | 10 | `NS-P-4-NCNAME` | 5 |
| `NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES` | 8 | `WFC-PARSED-ENTITY` | 4 |
| `WFC-NO-EXTERNAL-ENTITY-REFERENCES` | 3 | `WFC-NO-LT-IN-ATTRIBUTE-VALUES` | 3 |
| `WFC-ELEMENT-TYPE-MATCH` | 2 | `NSC-PREFIX-DECLARED` | 2 |
| `P-10-ATTVALUE` | 1 | `NSC-NO-PREFIX-UNDECLARING` | 1 |
| `OUT-OF-SCOPE-UNREAD-ENTITY` | 1 | `OUT-OF-SCOPE-ENCODING` | 1 |

Not named by any test in scope:

- **`P-39-ELEMENT`, `P-66-CHARREF`, `P-28B-INTSUBSET`:** the rule IDs of component checkers (an
  element, a character reference, an internal subset). The whole-document outcome checks [1]
  first, so a document that breaks one of these productions is rejected as `P-1-DOCUMENT`; they
  are exercised by `formats/xml/spec/tests` through their own checkers.
- **`WFC-PE-BETWEEN-DECLARATIONS`:** a whole-document verdict (`spec_expansion_result`): an
  internal parameter entity referenced between declarations whose replacement text is not whole
  declarations. No test in scope breaks it first. `formats/xml/spec/tests/expansion.rs` and
  `formats/xml/spec/tests/params.rs` exercise it, and the mutation fuzzer reached it against the reference
  parsers in its second campaign (2026-12-09): inputs in its corpus, mutated from `xmltest/valid/sa`
  and IBM tests with a parameter entity whose text is a broken `<!ATTLIST` or `<!ENTITY`, are
  rejected with it, and all three reference parsers reject them too.

The namespace `not-wf` tests of [ledger 0027](../ledger/0027.md) now all agree. Every test in scope
that should be accepted and is rejected is in ledger 0031; the one that is unsupported is in
ledger 0032.
