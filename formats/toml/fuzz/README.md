# TOML's differential fuzzing

Section 5 of the [scope record](../docs/0001-scope.md): the verified parser and four independent
parsers read the same texts, and what they read is compared. The proofs say that the parser follows
the spec. This looks for places where the spec itself, or the trusted code around it, says something
other than TOML.

```bash
scripts/fetch-toml-test.sh
scripts/fetch-toml-refs.sh                               # needs git, a C++20 compiler, Cargo and Go
python3 formats/toml/fuzz/run.py --seed 7 --count 200000 # and every short text (--no-short skips them)
```

## The parsers

| Parser | Driver | Written in |
|---|---|---|
| `pruvo-toml` | [`parser/examples/toml_dump.rs`](../parser/examples/toml_dump.rs), nesting up to 1000 | Rust, verified |
| tomli, the library behind Python's `tomllib` | [`refs/pytomli.py`](refs/pytomli.py) | Python |
| toml-rs | [`refs/toml-rs/`](refs/toml-rs/src/main.rs) | Rust |
| toml++ | [`refs/tomlplusplus.cpp`](refs/tomlplusplus.cpp) | C++ |
| BurntSushi/toml | [`refs/burntsushi/`](refs/burntsushi/main.go) | Go |

Their versions are in [PINS.md](../../../PINS.md).

A driver reads one text per line, in hex, and writes one line for each: `reject`, or the value.
Strings are code points (`'<61><1F600>'`), and every element and member is followed by a comma.
`pruvo-toml`'s line also ends with the rule, or `ok`.

## What is compared

Pruvo keeps more of the text than the others do, so the drivers bring values to one form:

- an integer in decimal, whatever its size;
- a float as the nearest binary64, by its bits, so `-0.0` is not `0.0`; every `nan` is the same;
- a date and time by its fields, with seconds left out as 0 and the offset in minutes, so `Z` and
  `-00:00` are the same;
- a table's members sorted by name, since TOML gives them no order.

TOML leaves two more things to the parser, and `run.py` allows them (`ALLOWED`): a fraction of a second
cut to 6 digits (tomli) or 9 (the rest), and a CRLF in a multi-line string read as LF (all but toml-rs).

To check a parser that is not in this table, see [Checking a parser from outside](../../../docs/parser-checks/README.md).

## The texts

- **Every short text**: over ten small alphabets, for numbers, strings, escapes, dates, brackets and
  control characters; every document of up to 4 lines from 20 headers, dotted keys and inline tables
  that meet; and strings of up to 4 bytes from both sides of each edge in UTF-8's table. 1,779,426 texts.
- **Random texts** from the grammar, weighted toward the table rule, limits of dates and numbers,
  escapes and nesting, and small mutations of them and of toml-test's files.

The answers must be the same line. A difference is accepted only for a reason in the
[ledger](../ledger/README.md). For most entries, `run.py` takes the entry's cause out of the text and
asks again, and the two must then agree (`LEDGER`). Entries 0008, 0009 and 0012 cannot be taken out, and
need the other parsers to side with Pruvo instead; each entry says how. Anything else is minimized and
printed, and the run fails.

## Campaigns

### 2026-12-27, `--seed 20261227 --count 5000000`

6,779,426 texts in 5.9 minutes, with Python 3.13.18. No unexplained difference.

| Outcome of `pruvo-toml` | Texts |
|---|---|
| accepted | 1,582,687 |
| rejected, `TOML-TEXT` | 2,846,230 |
| rejected, `TOML-ILLEGAL-BYTE-SEQUENCE` | 720,699 |
| rejected, `TOML-TABLE` | 695,973 |
| rejected, `TOML-KEY` | 532,437 |
| rejected, `TOML-DATE-TIME` | 345,414 |
| rejected, `TOML-ESCAPE` | 37,046 |
| rejected, `TOML-BYTE-ORDER-MARK` | 18,940 |

Texts whose difference has an entry as its only reason. A few thousand more have two or more.

| Ledger | tomli | toml-rs | toml++ | BurntSushi/toml |
|---|---|---|---|---|
| [0002](../ledger/0002.md), byte order mark | | 1,073 | 1,072 | 1,071 |
| [0003](../ledger/0003.md), second 60 | 19,440 | | 10,476 | 20,103 |
| [0004](../ledger/0004.md), integers beyond 64 bits | | 27,987 | 27,414 | 27,287 |
| [0005](../ledger/0005.md), floats too large | | 6,959 | 6,820 | 6,788 |
| [0006](../ledger/0006.md), year 0000 | 5,757 | | | |
| [0007](../ledger/0007.md), offsets that do not exist | | | | 1,455 |
| [0008](../ledger/0008.md), the table rule | | | | 100,893 |
| [0009](../ledger/0009.md), the table rule | | 323 | | |
| [0010](../ledger/0010.md), newline beside `=` | | 79 | | |
| [0011](../ledger/0011.md), empty keys | | | | 1,547 |
| [0012](../ledger/0012.md), arrays and tables at one path | | | | 6 |
| [0013](../ledger/0013.md), quotation marks | | | | 1 |

`LIMIT-NESTING-DEPTH` is not compared, since the limit is the caller's; the parser's tests cover it.

Four faults put into the parser on purpose were each found and minimized: years divisible by 400 not
taken as leap years (`a=2000-02-29`), `[[a]]` allowed on a table that a header only implied, U+007F
allowed in a string, and a dotted key refused in such a table.
