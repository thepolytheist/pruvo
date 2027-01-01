# CBOR's differential fuzzing

Section 8 of the [scope record](../docs/0001-scope.md): the specification and five independent parsers, two of them
verified, read the same inputs, and what they read is compared. The specification answers through its checker, which is
[proven](../docs/0002-theorems.md) to say what the specification says. So this looks for places where the specification
says something other than RFC 8949.

```bash
scripts/fetch-cbor-refs.sh                               # the other parsers; needs git, cc, cargo, go, pip
python3 formats/cbor/fuzz/run.py --seed 7 --count 200000 # and every short input (--no-short skips them)
```

## The parsers

| Name | Parser | Driver | How it is set |
|---|---|---|---|
| | `pruvo-cbor-spec` | [`spec/examples/outcomes.rs`](../spec/examples/outcomes.rs) | nesting up to 1000 |
| `vest` | Vest's `cbor` module, verified with Verus | [`refs/rust/`](refs/rust/src/main.rs) | `CborFmt<false>`, nesting up to 400 |
| `vest-det` | the same, for the deterministic form | the same | `CborFmt<true>`, nesting up to 400 |
| `evercbor` | EverCBOR, verified with F* | [`refs/evercbor.c`](refs/evercbor.c) | `CBORNondet`, no bound on maps within keys |
| `evercbor-det` | the same, for the deterministic form | the same, with `-DDET` | `CBORDet` |
| `fxamacker` | fxamacker/cbor, in Go | [`refs/fxamacker/`](refs/fxamacker/main.go) | rejects duplicate keys, takes byte strings as keys, nesting up to 1000 |
| `ciborium` | ciborium, in Rust | [`refs/rust/`](refs/rust/src/main.rs) | reads a `Value`, nesting up to 400 |
| `cbor2` | cbor2, for Python | [`refs/pycbor2.py`](refs/pycbor2.py) | rejects duplicate keys, nesting up to 900 |

Their versions are in [PINS.md](../../../PINS.md). `vest-det` and `evercbor-det` are compared with the deterministic form
(RFC 8949 §4.2.1), and the others with basic validity (§5.3.1). A parser that takes an input that is well-formed but not valid
must still give the value it has.

To check a parser that is not in this table, see [Checking a parser from outside](../../../docs/parser-checks/README.md).

## The lines

A driver reads one input per line, in hexadecimal, and writes one line for each: `reject`, `limit` if it stops at a limit of
its own, or the value. Bytes after the item are a rejection. A value says nothing of how it was encoded:

| Item | Written as |
|---|---|
| Integer | decimal: `-5` |
| Byte string, text string | `h` or `t`, and the bytes in hexadecimal, with chunks joined: `h00ff`, `t61` |
| Array, map | `[1,2]` and `{1:2,3:4}`, with a map's pairs in the order of their text, and duplicates kept |
| Tag | the number, and the content: `32(t61)` |
| Floating-point number | `f` and the 16 digits of its binary64, a NaN's significand included: `f3ff0000000000000` |
| Simple value | `s` and the number: `s20` is `false`, `s22` is `null` |

`outcomes` writes four fields: `ok` or the rule at each of the three levels, and the value or `-`.

## The inputs

- **Every short input:** up to 2 bytes, and up to 5 bytes from a set of 14, which has a head of each major type.
- **Random inputs** made as trees, weighted toward the edges of lengths and numbers, NaNs, equal keys in different encodings and
  keys that are almost equal. A part of them keep to the deterministic form. Small mutations are made to some.

A difference is accepted only for a reason in the [ledger](../ledger/README.md), and only if the parser agrees once that
reason is taken out of the input (`LEDGER` in `run.py`). Anything else is minimized and printed, and the run fails.

## Campaigns

### 2027-01-01, `--seed 20270101 --count 4000000`

4,644,777 inputs in 9 minutes, with Python 3.13.18. No unexplained difference, and no fault found in the
specification.

| The specification says | Inputs |
|---|---|
| valid and deterministic | 1,915,005 |
| valid, `CBOR-DET-ARGUMENT` | 320,764 |
| valid, `CBOR-DET-FLOAT` | 62,680 |
| valid, `CBOR-DET-KEY-ORDER` | 3,402 |
| valid, `CBOR-DET-LENGTH` | 108,977 |
| `CBOR-BREAK` | 149,978 |
| `CBOR-DUPLICATE-KEY` | 177,429 |
| `CBOR-INDEFINITE-LENGTH` | 35,345 |
| `CBOR-RESERVED-INFO` | 72,758 |
| `CBOR-SIMPLE-VALUE` | 17,454 |
| `CBOR-STRING-CHUNK` | 188,406 |
| `CBOR-TRAILING-DATA` | 917,038 |
| `CBOR-TRUNCATED` | 590,604 |
| `CBOR-UTF8` | 84,937 |

| Explained difference | Ledger | Inputs |
|---|---|---|
| `cbor2`: equal NaN keys not seen | [0007](../ledger/0007.md) | 7,057 |
| `cbor2`: a signaling NaN made quiet | [0008](../ledger/0008.md) | 24,679 |
| `cbor2`: tags interpreted | [0009](../ledger/0009.md) | 132,432 |
| `cbor2`: Python's equality of keys | [0011](../ledger/0011.md) | 5,689 |
| `ciborium`: duplicate keys passed on | [0005](../ledger/0005.md) | 60,187 |
| `ciborium`: a signaling NaN made quiet | [0008](../ledger/0008.md) | 28,854 |
| `ciborium`: tags interpreted | [0009](../ledger/0009.md) | 7,300 |
| `ciborium`: `undefined` read as `null` | [0010](../ledger/0010.md) | 131,531 |
| `ciborium`: malformed input accepted | [0013](../ledger/0013.md) | 117 |
| `ciborium`: simple values refused | [0014](../ledger/0014.md) | 274,686 |
| `evercbor`: no floating-point numbers | [0003](../ledger/0003.md) | 707,131 |
| `evercbor`: no indefinite lengths | [0004](../ledger/0004.md) | 260,163 |
| `evercbor-det`: no floating-point numbers | [0003](../ledger/0003.md) | 490,580 |
| `fxamacker`: equal NaN keys not seen | [0007](../ledger/0007.md) | 15,300 |
| `fxamacker`: a signaling NaN made quiet | [0008](../ledger/0008.md) | 24,058 |
| `fxamacker`: tags interpreted | [0009](../ledger/0009.md) | 57,023 |
| `fxamacker`: `undefined` read as `null` | [0010](../ledger/0010.md) | 108,203 |
| `fxamacker`: keys that Go cannot hash | [0012](../ledger/0012.md) | 126,720 |
| `vest`: duplicate keys passed on | [0005](../ledger/0005.md) | 177,429 |
| `vest-det`: rules that it does not check yet | [0006](../ledger/0006.md) | 155,665 |

An input with several causes counts once for each. The two verified libraries differ from the specification only in what
they leave out: floating-point numbers and indefinite lengths in EverCBOR, and in Vest duplicate
keys and some rules of the deterministic form.

Four faults were put into the checker on purpose, and each was found and minimized: `f8 18` taken as a simple value, -0.0 and
0.0 taken as two keys, two tags with different numbers taken as one key, and keys compared in the wrong order. The third was
missed at first, because random keys were never that close. The generator now makes keys that differ in one place.
