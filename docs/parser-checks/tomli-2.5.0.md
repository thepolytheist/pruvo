# tomli 2.5.0 against TOML 1.1.0

- **Verdict:** tomli follows TOML 1.1.0 in everything checked except two kinds of date and time that it rejects: the year 0000 and leap seconds. So "100%" is not quite right, though it does pass all of toml-test.
- **Claim:** "100% spec compliant: passes all tests in toml-lang/toml-test test suite" ([README](https://github.com/hukkin/tomli#why-this-parser)), for TOML 1.1.0
- **Source:** https://github.com/hukkin/tomli, the wheel on PyPI for CPython 3.13 on x86-64 Linux
- **Checked:** 2026-12-31, with `scripts/check-outside-parser.py toml`, seed 20261231, 4,000,000 random texts

## Differences

| Input | Class | Pruvo | The parser | What it is |
|---|---|---|---|---|
| `a = 0000-01-01\n` | bug | `{'<61>':D0000-01-01,}` | reject | As in [ledger 0006](../../formats/toml/ledger/0006.md): Year 0000 |
| `a=1990-12-31T23:59:60Z` | bug | `{'<61>':D1990-12-31T23:59:60+0,}` | reject | A real leap second, the example of RFC 3339 §5.8 |
| `t = 07:32:60\n` | ambiguity | `{'<74>':T07:32:60,}` | reject | As in [ledger 0003](../../formats/toml/ledger/0003.md): Second 60 in any minute |
| `a="""x\r\ny"""` | allowed | `{'<61>':'<78><D><A><79>',}` | `{'<61>':'<78><A><79>',}` | A CRLF in a multi-line string, read as LF |

- Fractions of a second are cut to 6 digits. TOML asks for at least 3.

## What was run

- **toml-test**, at the commit in [PINS.md](../../PINS.md): 218 valid and 502 invalid files. 0 wrong.
- **Known differences:** the 15 inputs of the ledger and the script. 4 differ, listed above.
- **Fuzzing:** 5,779,426 texts, of which Pruvo accepts 1,300,193. 36,243 differ only for the reasons above, and 0 for others.
- **Faults put in front of the parser**, to show that this run finds them:
  - takes `1__0` as a number: found, `a=1__1`
  - takes February 30 as February 28: found, `-=0001-02-30`
  - reads `-0.0` as `0.0`: found, `b=-0.0`
  - takes a header given twice in a row: found, `[a]\n[a]`

## Limits

With its default settings, tomli stops at about 400 nested arrays or inline tables and at 1,000 parts in a
key (`RecursionError`), and Python stops at integers of more than 4,300 digits (`ValueError`, not tomli's
own error). TOML sets no such limits, and asks only for 64-bit integers. The driver raises the last one.

Both bugs come from Python's `datetime`, whose years start at 1 and whose seconds end at 59. The
second is Pruvo's reading: TOML's grammar allows second 60 "based on leap second rules", and this
minute had a leap second.

This is evidence from tests, not a proof: Pruvo's parser is proven, and this one was compared with it.
