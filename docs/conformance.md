# W3C conformance suite: verdicts

The W3C XML Conformance Test Suite (`xmlts20130923`, pinned in `PINS.md`) run through the
verified checkers, verdicts only (plan §5.1). Canonical output is not compared yet: it needs the
output tree (plan §4, steps 6 and 7).

Run it with:

```bash
scripts/fetch-xmlts.sh
python3 oracle/spike/xmlts_run.py          # add --list to print every disagreement
```

The runner, `oracle/spike/xmlts_run.py`, reads `oracle/xmlts/xmlconf.xml` and the catalogs it
includes. Its docstring gives the rules for scope, decoding and the internal subset. Pruvo's
verdict is `oracle/examples/suite_check.rs`: [1] document, the internal subset ([28b], WFC PEs
in Internal Subset), Element Type Match, Unique Att Spec, the step-2 entity rules, then
`check_expansion` with `DEFAULT_BUDGET`.

For a non-validating processor (plan §5.1 step 2):

- `not-wf` must be rejected;
- `valid` and `invalid` must be accepted, since validity is out of scope;
- `error` may go either way, and the verdict is only recorded.

## Results (2026-12-03, after decision 0010)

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
| XML 1.0 | valid | 594 | 0 |
| XML 1.0 | invalid | 158 | 0 |
| Namespaces 1.0 | not-wf | 1 | 23 ([ledger 0027](../ledger/0027.md)) |
| Namespaces 1.0 | valid | 7 | 0 |
| Namespaces 1.0 | invalid | 17 | 0 |

`error` tests: 7 accepted, 1 rejected (recorded, not compared).

Every disagreement is in the ledger:

- **[0026](../ledger/0026.md), 3 tests:** the encoding declaration does not match the encoding
  of the bytes (§4.3.3). The spec starts from characters, so it has no encoding layer yet.
- **[0027](../ledger/0027.md), 23 tests:** Namespaces in XML 1.0 is not specified yet.

No test in scope is rejected that should be accepted.
