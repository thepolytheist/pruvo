# JSON's differential fuzzing

Section 5 of the [scope record](../docs/0001-scope.md): the verified parser and three independent
parsers read the same texts, and what they read is compared. The proofs say that the parser follows
the spec. This looks for places where the spec itself, or the trusted code around it, says something
other than JSON.

```bash
scripts/fetch-jsontestsuite.sh
scripts/fetch-json-refs.sh                               # yyjson and RapidJSON; needs git, cc, c++
python3 formats/json/fuzz/run.py --seed 7 --count 200000 # and every short text (--no-short skips them)
```

## The parsers

| Parser | Driver | How it is set |
|---|---|---|
| `pruvo-json` | [`parser/examples/dump.rs`](../parser/examples/dump.rs) | nesting up to 1000 |
| yyjson | [`refs/yyjson.c`](refs/yyjson.c) | numbers as raw text, everything else off |
| RapidJSON | [`refs/rapidjson.cpp`](refs/rapidjson.cpp) | SAX reader, numbers as text, UTF-8 checked, its own stack |
| Python's `json` | [`refs/pyjson.py`](refs/pyjson.py) | hooks that keep each member and each number's text; `NaN` and `Infinity` rejected |

Their versions are in [PINS.md](../../../PINS.md). All of them report a number as it is written and
every member of an object, repeated names included, so nothing is lost in the comparison.

A driver reads one text per line, in hex, and writes one line for each: `reject`, or the value.
Numbers are as written, strings are code points (`'<61><1F600>'`), and every element and member is
followed by a comma. `pruvo-json`'s line also ends with the rule, or `ok`.

To check a parser that is not in this table, see [Checking a parser from outside](../../../docs/parser-checks/README.md).
[`refs/serde-json/`](refs/serde-json/src/main.rs) is the driver of [one such check](../../../docs/parser-checks/serde_json-1.0.158.md);
`run.py` does not use it.

## The texts

- **Every short text** over seven small alphabets, up to 4 to 6 characters, and every string of up
  to 4 bytes taken from both sides of each edge in UTF-8's table: 2,025,981 texts.
- **Random texts** from the grammar, weighted toward repeated names, escapes, surrogates,
  noncharacters, long numbers and nesting, and small mutations of them and of JSONTestSuite's files.

The answers must be the same line. A difference is accepted only for a reason in the
[ledger](../ledger/README.md), and only if the other parser reads the right value once that reason is
taken out of the text (`LEDGER` in `run.py`). Anything else is minimized and printed, and the run
fails. `run.py` also works out the strict profile's verdict from the value, with code of its own, and
compares it with the verified check's.

## Campaigns

### 2026-12-27, `--seed 20261227 --count 5000000`

7,025,981 texts in 5.4 minutes, with Python 3.13.18. No unexplained difference.

| Outcome of `pruvo-json` | Texts |
|---|---|
| accepted, strict profile `ok` | 1,988,578 |
| accepted, `IJSON-UNIQUE-NAMES` | 315,809 |
| accepted, `IJSON-NO-SURROGATES` | 235,997 |
| accepted, `IJSON-NO-NONCHARACTERS` | 84,350 |
| rejected, `JSON-TEXT` | 3,182,957 |
| rejected, `JSON-ILLEGAL-BYTE-SEQUENCE` | 1,205,277 |
| rejected, `JSON-BYTE-ORDER-MARK` | 13,013 |

| Explained difference | Ledger | Texts |
|---|---|---|
| yyjson rejects a lone surrogate escape | [0002](../ledger/0002.md) | 424,972 |
| RapidJSON rejects a lone surrogate escape | [0002](../ledger/0002.md) | 335,781 |
| RapidJSON rejects a large exponent | [0003](../ledger/0003.md) | 117,532 |
| RapidJSON, a text with both | 0002, 0003 | 89,191 |

RapidJSON's driver corrects a third difference, a zero byte after the value
([0004](../ledger/0004.md)). `LIMIT-NESTING-DEPTH` is not compared, since the limit is the caller's;
the parser's tests cover it.

Three faults put into the parser on purpose were each found and minimized: a wrong rule for leading
zeros (`00`), the last low surrogate left out of a pair (`"\uD800\uDFFF"`), and a missed
noncharacter (`"\ufffe"`).
