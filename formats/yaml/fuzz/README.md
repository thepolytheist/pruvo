# YAML's differential fuzzing

Section 7 of the [scope record](../docs/0001-scope.md): the verified parser and five independent
parsers read the same texts, and what they read is compared. The proofs say that the parser follows
the spec. This looks for places where the spec itself, or the trusted code around it, says something
other than YAML. `run.py` compares how a text is read, and `values.py` what it stands for ([below](#comparing-values)).

```bash
scripts/fetch-yaml-test-suite.sh
scripts/fetch-yaml-refs.sh                               # needs git, a C compiler, CMake, Cargo, npm and a JDK
python3 formats/yaml/fuzz/run.py --seed 7 --count 200000 # and every short text (--no-short skips them)
```

## The parsers

| Parser | Driver | Written in |
|---|---|---|
| `pruvo-yaml` | [`parser/examples/yaml_dump.rs`](../parser/examples/yaml_dump.rs) | Rust, verified |
| libfyaml | [`refs/libfyaml.c`](refs/libfyaml.c) | C |
| saphyr | [`refs/saphyr/`](refs/saphyr/src/main.rs) | Rust |
| eemeli/yaml | [`refs/eemeli/`](refs/eemeli/index.js) | JavaScript |
| snakeyaml-engine | [`refs/SnakeYaml.java`](refs/SnakeYaml.java) | Java |
| libyaml | [`refs/libyaml.c`](refs/libyaml.c) | C |

Their versions are in [PINS.md](../../../PINS.md). On the YAML test suite's 402 inputs the drivers differ
from the expected result as often as they did in the scope record's trial: libfyaml and saphyr on 2,
eemeli/yaml on 7, snakeyaml-engine on 45 and libyaml on 70.

A driver reads one text per line, in hex, and writes one line for each: `reject`, or the events of the
YAML test suite, with strings as code points (`='<61><1F600>'`). `pruvo-yaml`'s line also ends with
`ok`, or with the rule.

## What is compared

The events: documents, collections, scalars with their text, anchors, aliases and tags. Styles are left
out, but for whether a scalar is plain, which decides what an untagged one is. saphyr numbers the anchors instead
of naming them, so its line is compared with the names numbered. An alias to nothing is rejected for
the parsers that leave that to a later step.

**Five parsers rarely agree.** On texts that are not ordinary, each has readings of its own, and
snakeyaml-engine and libyaml follow YAML 1.1 in places. So a text is settled if at least three of the
five give Pruvo's answer. The majority decides only what has to be looked at: what is right is what the
standard says, and each entry of the [ledger](../ledger/README.md) cites it.

A text that is not settled needs a reason from the ledger. For each entry, `run.py` has the parsers that it is
about and a way to take its cause out of a text (`LEDGER`). It takes out one cause after another, and the
text is explained when Pruvo accepts what is left and three of the five read the same. At every step, a parser
that no longer differs must be one that the entry is about. Without that rule, a fix that cuts too much out of
a text would hide a fault. Anything else is minimized and printed, and the run fails.

**Encodings** are compared with Python's: random byte strings go through the table of §5.2 and Python's
codec, and Pruvo must give the same for the bytes as for the text in UTF-8.

## The texts

- **Every short text** over fourteen small alphabets, for indicators, indentation, block scalars and their
  headers, tabs, quoted scalars, escapes, directives, tags, document markers and characters that are not
  printable. 4,940,266 texts, some more than once.
- **Random texts**: pieces put after one another, documents made from the grammar, and small mutations of
  those and of the test suite's files.

Two limits are left out: `LIMIT-NESTING-DEPTH`, which is the caller's, and keys of more than 1024
characters. The parser's tests cover the first, and the scope record's section 5 has the parsers' answers to
the second.

## Campaigns

### 2026-12-28, `--seed 20261228 --count 3000000`

7,674,081 texts, and 600,000 byte strings for the encodings, in under half an hour, with Python 3.13.18. No
unexplained difference, and no fault in the encodings.

| Outcome of `pruvo-yaml` | Texts |
|---|---|
| accepted | 2,938,612 |
| rejected, `YAML-STREAM` | 4,500,691 |
| rejected, `YAML-ALIAS` | 227,007 |
| rejected, `YAML-TAG` | 6,115 |
| rejected, `YAML-ESCAPE` | 1,236 |
| rejected, `YAML-DIRECTIVE` | 420 |

On 763,559 of them, at most two of the five gave Pruvo's answer, and the ledger explains why. On the
others, this is how often each parser was in the minority:

| libfyaml | saphyr | eemeli/yaml | snakeyaml-engine | libyaml |
|---|---|---|---|---|
| 133,178 | 77,126 | 240,516 | 421,266 | 606,281 |

The entries that explain the 763,559 texts. A text with several causes counts for each.

| Ledger | Texts |
|---|---|
| [0005](../ledger/0005.md), a block scalar whose last line has no line break | 258,066 |
| [0006](../ledger/0006.md), an indentation indicator at the top level | 128,400 |
| [0009](../ledger/0009.md), a byte order mark inside a document | 298,403 |
| [0010](../ledger/0010.md), tabs before a node or a block scalar's text | 42,548 |
| [0011](../ledger/0011.md), a line of a double-quoted scalar with only an escaped line break | 4,198 |
| [0012](../ledger/0012.md), tags that are not local and have no URI scheme | 786 |
| [0013](../ledger/0013.md), `!` in the suffix of a tag shorthand | 583 |
| [0014](../ledger/0014.md), `:` before a bracket in a flow collection | 190 |
| [0015](../ledger/0015.md), a tag or an anchor that touches a bracket | 10 |
| [0016](../ledger/0016.md), a verbatim tag that touches the `:` of its key | 13 |
| [0017](../ledger/0017.md), a key of a flow mapping and its `:` on different lines | 3,562 |
| [0018](../ledger/0018.md), a plain scalar that starts with `:` after a space in a flow collection | 1,708 |
| [0019](../ledger/0019.md), `?` or `-` before a flow indicator | 120 |
| [0020](../ledger/0020.md), a block collection on the line of an implicit key | 232 |
| [0021](../ledger/0021.md), characters that are not printable | 14,235 |
| [0022](../ledger/0022.md), `...` where no document is open | 15,063 |
| [0023](../ledger/0023.md), a block scalar at the top level whose text is not indented | 5 |
| [0024](../ledger/0024.md), what libfyaml reads in another way | 56 |
| [0025](../ledger/0025.md), what saphyr reads in another way | 6 |
| [0026](../ledger/0026.md), what eemeli/yaml reads in another way | 5,743 |
| [0027](../ledger/0027.md), what snakeyaml-engine and libyaml read in another way | 8,096 |
| [0028](../ledger/0028.md), lines of a flow node that are not indented | 13,552 |
| [0029](../ledger/0029.md), an entry of a block mapping or a flow collection with no key | 21,644 |
| [0030](../ledger/0030.md), `?` with nothing after it in a flow sequence | 8 |
| [0031](../ledger/0031.md), a comment that touches what is before it | 4 |
| [0032](../ledger/0032.md), two escaped surrogates that make one character | 7,370 |
| [0033](../ledger/0033.md), lines of spaces in a block scalar with no text | 1,399 |

The search for an explanation is not complete. While it was written, about one random text in a million, each with many
causes at once, was left over; the ones looked at had only causes that are in the ledger, and the search was
extended until this campaign had none. Another seed may leave one. It has to be read by hand.

Five faults put into the parser on purpose were each found and minimized, with 40,000 random texts (the
fourth with short texts): `}` taken as part of a plain scalar (`{x}`), an empty line lost at the end of
`>+`, one lost where a line is folded (`a`, two empty lines, `"`), `\_` read as a space (`"\_"`), and
`"":a` in a flow mapping not read as a key and its value.

## Comparing values

`values.py` compares what a text stands for, once it is read ([record 0004](../docs/0004-values-scope.md),
section 9): the types of scalars, tags, equal keys and aliases.

```bash
scripts/fetch-yaml-refs.sh
python3 formats/yaml/fuzz/values.py --seed 7 --count 100000 # and every short text (--no-short skips them)
```

| Parser | Driver | Its options |
|---|---|---|
| `pruvo-yaml` | [`parser/examples/yaml_load.rs`](../parser/examples/yaml_load.rs) | Limits above what these texts need |
| saphyr | [`refs/saphyr/src/bin/load.rs`](refs/saphyr/src/bin/load.rs) | Its own |
| eemeli/yaml | [`refs/eemeli/load.js`](refs/eemeli/load.js) | Its own |
| snakeyaml-engine | [`refs/LoadSnakeYaml.java`](refs/LoadSnakeYaml.java) | The Core schema |
| js-yaml | [`refs/js-yaml/load.js`](refs/js-yaml/load.js) | Its own |

libfyaml and libyaml are left out, since their drivers give events and not values. A driver writes `reject`, or the
values and `ok`. Numbers are compared in binary64, since the other parsers round. What a parser has no way to show is not a
difference: JavaScript does not tell `1` from `1.0`, and only saphyr shows tags.

**The texts are made from trees**, in block or flow style with syntax that every parser reads alike, so a difference is about
the values. They are:

- every plain scalar of up to five characters of `01.e+-xo`, and the schema's words in each mix of cases;
- each of 26 tags on each of 65 nodes;
- every mapping with two of 70 keys, equal or not, written out and through an alias;
- every short text of anchors, aliases and brackets, up to six pieces;
- random trees, with numbers that are often equal and written in other ways.

**No majority counts here.** Each parser must give Pruvo's values. If it does not, `LEDGER` in `values.py` has what that
parser takes in another way, each with a change to the tree that takes the cause out. The difference is explained
if the parser agrees with Pruvo on what is left, and not otherwise. For keys, the script works out by the standard which
two are equal, and by the parser's own way, and changes only a key on which these disagree. Anything else is minimized and
printed, and the run fails. snakeyaml-engine is not asked about a value that holds itself, which it can take forever to
hash.

### Campaign of 2026-12-28, `--seed 20261228 --count 1000000`

748,177 texts, without those that came twice, and no unexplained difference.

| Outcome of `pruvo-yaml` | Texts |
|---|---|
| accepted | 487,154 |
| rejected, `YAML-TAG-CONTENT` | 206,853 |
| rejected, `YAML-DUPLICATE-KEY` | 42,158 |
| rejected, `YAML-CYCLE` | 12,011 |
| rejected, `YAML-STREAM` | 1 |

How many texts each parser takes in another way, and why. A text with several causes counts for each.

| Ledger | saphyr | eemeli/yaml | snakeyaml-engine | js-yaml |
|---|---|---|---|---|
| All | 301,068 | 247,405 | 203,241 | 148,837 |
| [0034](../ledger/0034.md), an alias inside what it names | 15,833 | 18,126 | 22,385 | 4,480 |
| [0035](../ledger/0035.md), tags that the schema does not define | 151,101 | 102,548 | 122,954 | 111,386 |
| [0036](../ledger/0036.md), which keys are equal | 193 | 51,886 | 344 | 6,258 |
| [0037](../ledger/0037.md), a tag on a node that it does not allow | 165,240 | 175,486 | 36,045 | 485 |
| [0038](../ledger/0038.md) to [0041](../ledger/0041.md), that parser's own | 68,305 | 7,382 | 85,186 | 56,616 |

On 37,352 texts none of the four gives Pruvo's answer, mostly for a tag or an alias that Pruvo rejects. There the
standard and the proofs have to do without them.

Six faults put into the loader on purpose were each found with 25,000 random texts, or with the short ones: an alias that
takes the wrong node, a power of ten that is off by one, a sign that is lost, two tags taken for the same, `.NaN` not
read as a float, and keys that are not sorted.
