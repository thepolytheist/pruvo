# Checking a parser from outside

Someone asks whether a parser keeps to its standard, or whether a claim like "100% compliant" holds.
Pruvo has a parser or checker proven to follow its written spec, a fuzzer and a ledger of known differences for the
format, so the question takes minutes. This is how to answer it the same way each time. It works for
TOML, JSON and CBOR.

| Check | Verdict |
|---|---|
| [tomli 2.5.0](tomli-2.5.0.md) | TOML 1.1.0, except the year 0000 and leap seconds |
| [serde_json 1.0.158](serde_json-1.0.158.md) | RFC 8259 with its default features, within the limits the RFC allows; not with `arbitrary_precision` or `raw_value` |

## The steps

1. **Write down the claim** in the parser's own words, with its version and the version of the standard
   it is about. Pruvo's are TOML 1.1.0, RFC 8259 and RFC 8949. A claim about another version can't be checked here.
2. **Find or write a driver** ([below](#the-driver)). Test what users install, not only the source.
3. **Run the check.** It takes about a minute or two.

   ```bash
   scripts/fetch-toml-test.sh            # for JSON, scripts/fetch-jsontestsuite.sh; CBOR needs none
   python3 scripts/check-outside-parser.py toml --name tomli --version 2.5.0 \
       --claim '"100% spec compliant"' --source https://github.com/hukkin/tomli \
       --out docs/parser-checks/tomli-2.5.0.md -- python3 formats/toml/fuzz/refs/pytomli.py
   ```

4. **Sort what it left as TODO.** Read the standard's text for each, and give it a class: `bug` (the
   text decides against the parser), `ambiguity` (the text can be read both ways, or leaves it open) or
   `allowed` (the text lets a parser do this). The text decides, not what most parsers do. If it decides
   against Pruvo, stop: that is a fault in Pruvo's spec, and it goes in the format's ledger.
5. **Look at the parser's own limits**, such as nesting or the size of numbers, with its default
   settings. A driver often raises them, so the run does not see them.
6. **Write the verdict** in one sentence, and add a row to the table above if the report is kept.

Only a difference that says something about Pruvo's spec belongs in a ledger. Reporting a bug to the
parser's authors is the maintainer's decision: some projects don't want reports that AI helped write.

## What the run does

- It asks the parser about the example of **every ledger entry** for the format, and a few cases of its
  own. That finds the known differences this parser has, with their class.
- It reads the **official suite** and the **fuzzer's texts**, and compares verdicts and values. A
  difference is put down to a known one only if the two parsers agree once its cause is taken out of the
  text. Anything else is minimized and marked TODO.
- It puts **mistakes in front of the parser on purpose**, such as reading `1__0` as `10`, by changing
  the text before the parser sees it. If one is not found, the run fails, because it shows nothing.

The result is evidence, not a proof. Only Pruvo's side of the comparison is proven.

## The driver

A driver reads one text per line, in hex, and writes one line for each:

- `reject` if the parser refuses the text;
- `limit` if it stops at a limit of its own, which is not counted as a difference;
- the value otherwise. Strings are code points (`'<61><1F600>'`), and every element and member is
  followed by a comma: `['<61>',true,]`, `{'<61>':1,}`.

| | TOML | JSON |
|---|---|---|
| Integers and floats | decimal; `f` and the 16 hex digits of the binary64 (`fnan` for any NaN) | as written, or all as `f` and 16 hex digits |
| Dates and times | `D1979-05-27`, `T07:32:00.5`, and the offset in minutes (`+0`, `-480`) | |
| Members | sorted by name | in order, repeated names included, or only one for each name |

For CBOR, a value is written as [its fuzzer's README](../../formats/cbor/fuzz/README.md#the-lines) says, and not as in this table.
The check is of basic validity, §5.3.1 of the RFC, and not of tags' contents or of the deterministic form. A parser may pass duplicate
keys on, and the report says what it does with them.

The drivers of the [TOML](../../formats/toml/fuzz/README.md) and [JSON](../../formats/json/fuzz/README.md)
fuzzers, and [CBOR's](../../formats/cbor/fuzz/README.md), are examples in Python, C, C++, Rust and Go. The run finds out by asking which of these forms a
driver uses, and the report says what was compared less strictly for it.

The driver must not hide what the parser does: don't catch more than its own errors, and don't correct
its values. `pytomli.py` imports the pinned tomli, or the copy in `TOMLI_DIR`:

```bash
pip install --no-deps --target /tmp/tomli tomli==2.5.0
TOMLI_DIR=/tmp/tomli python3 scripts/check-outside-parser.py toml ...
```

## Adding a format

Add a class like `Toml` in [`check-outside-parser.py`](../../scripts/check-outside-parser.py): the suite's
files, how values may differ, and at least three planted mistakes. The texts and the causes come from
the format's `fuzz/run.py`.
