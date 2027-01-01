# HTML's differential fuzzing

Section 8 of the [scope record](../docs/0001-scope.md): the verified parser and four independent ones read the
same texts, and their answers are compared. `run.py` compares tokenizers, by their tokens and errors, and
`trees.py` whole parsers, by [their trees](#the-trees). The proofs say that the parser follows the spec. This
looks for places where the spec itself, or the trusted code around it, says something other than the standard.

```bash
scripts/fetch-html5lib-tests.sh
scripts/fetch-html-refs.sh                               # needs git, a C compiler, CMake, Cargo, npm and a JDK
python3 formats/html/fuzz/run.py --seed 7 --count 200000 # and every short text (--no-short skips them)
scripts/fetch-wpt.sh                                     # the tree tests, for trees.py
python3 formats/html/fuzz/trees.py --seed 7 --count 200000
```

## The parsers

| Parser | Driver | Written in | Its errors |
|---|---|---|---|
| `pruvo-html` | [`parser/examples/html_dump.rs`](../parser/examples/html_dump.rs), and [`html_tree.rs`](../parser/examples/html_tree.rs) for trees | Rust, verified | compared |
| lexbor | [`refs/lexbor.c`](refs/lexbor.c) | C | compared |
| html5ever, Servo's | [`refs/html5ever/`](refs/html5ever/src/main.rs) | Rust | sentences, not compared |
| validator.nu, from which Firefox's is translated | [`refs/ValidatorNu.java`](refs/ValidatorNu.java) | Java | sentences, not compared |
| parse5, jsdom's | [`refs/parse5/`](refs/parse5/index.js) | JavaScript | compared |

Their versions are in [PINS.md](../../../PINS.md).

A driver reads one case per line and writes one line for each. For the tokenizer, a case is four words: what the text is (`data`,
`rcdata`, `rawtext`, `script`, `plaintext` or `cdata`), the last start tag's name or `-`, `1` in SVG or MathML
and else `0`, and the text in UTF-8, in hex. The answer is two words. The first has the tokens, with every
string in hex and `-` for one that is missing:

| Token | Written |
|---|---|
| a run of characters | `t:text,` |
| a start tag | `s:name:self-closing:attribute=value;...,` |
| an end tag | `e:name,` |
| a comment | `c:text,` |
| a processing instruction | `p:target:data,` |
| a DOCTYPE | `d:name:public:system:force-quirks,` |
| the end of the file | `.` |

The second has the errors by the standard's names, with commas between them, `-` for none, or `?` from a
tokenizer that does not give those names.

## What is compared of the tokens

- **Tokens** must be the same. An end tag's attributes are left out, since several tokenizers drop them. The
  errors still say that there were some.
- **Errors** must be the same, in order, but for those of single characters in the input
  (`control-character-in-input-stream` and so on), whose place the standard leaves open ([ledger
  0001](../ledger/0001.md)). They are compared as a list of their own.
- **Texts are characters**, not bytes, since the tokenizers differ in how they are given bytes.

## The texts for the tokenizers

- **Every short text**: over 15 small alphabets, for tags, attributes, comments, DOCTYPEs, processing
  instructions, character references, CDATA sections and the ends of `title`, `style` and `script`; numbers at
  every edge of the rules for them; and each of the 2,231 names with 28 ways to go on, in text and in an
  attribute.
- **Random texts** of pieces of markup, and small mutations of them and of html5lib-tests' inputs.

A difference is accepted only for a reason in the [ledger](../ledger/README.md). `run.py` takes an entry's cause
out of the text and asks again, and the two must then agree (`LEDGER`). For entries 0004 and 0007, which are
about one error, it compares the answers without that error instead (`other_errors`). Anything else is minimized
and printed, and the run fails.

## The trees

A case for the whole parser is four words too: `tree`, what the text is given to, `1` if scripting is on and else
`0`, and the text in hex. The second word is `-` for a page, and an element such as `html:td` or `svg:desc` for a
fragment. The answer is two words: the tree in hex, written as in the Web Platform Tests, and `no`, `limited` or
`quirks` for the page's mode. `pruvo-html` adds the errors of its tree builder. If the page needs something that
is out of scope, its answer is the outcome's ID, and the case is only counted.

**What is compared** is the tree and, for a page, its mode. The tree builder's errors are not: the standard gives them no names.

**The texts:**

- **The Web Platform Tests' texts**, with and without scripting.
- **Every short page** of the tags of 24 small groups of elements that act on each other, such as `<table>`, `<td>`,
  `<a>` and `<p>`, up to five tags long, or seven for `<b>` and `<p>`.
- **Every pair** of the elements that the tree builder names, in seven settings, and every such element in a
  fragment for every other.
- **Formatting elements around blocks**, past the eight rounds of the adoption agency algorithm.
- **Every name and public identifier** in the spec's tables, whole, in other case, and with a character more or less.
- **Random pages and fragments** of tags, text, comments and DOCTYPEs, and small mutations of them and of
  the Web Platform Tests' texts.

None of them has a `<template for="…">` with a marker, since none of the four parsers patches. Patching is tested
by the pages in `parser/tests/patches.tsv`, and was compared with the trial script of
[record 0006](../docs/0006-patch-and-select-scope.md) when it was written. lexbor alone fills a
`<selectedcontent>`, by older rules ([ledger 0047](../ledger/0047.md)). The record also has the comparison with Chrome.

As for the tokenizers, `trees.py` accepts a difference only for a reason in the ledger. It takes one entry's cause out
of the text, and the parser that the entry names must then agree. If no entry is enough alone, it takes them
out one after the other. Entry 0048's fix is only for fragments, and the trees must be the same before it but for what is
in a `<selectedcontent>`.

## Campaigns

### 2027-01-01, trees, `--seed 22 --count 400000`

The first with `<selectedcontent>`. 2,125,490 texts, with Python 3.13.18. No unexplained difference, and no page was out of
scope. `<selectedcontent>` was the only reason of 149 differences: [0046](../ledger/0046.md) 133 times for html5ever and 10
for validator.nu, and [0047](../ledger/0047.md) 6 times for lexbor.

### 2026-12-31, trees, `--seed 20261231 --count 4000000`

5,656,359 texts, with Python 3.13.18. No unexplained difference. 1,185 pages were out of scope, all for `<selectedcontent>`.

133 errors of the tree builder were seen, each a kind of error and the insertion mode it was in. The rarest came once:
a template that is closed over an open element "in template". `parser/tests/tree-errors.tsv` has a page for each.

Texts whose difference has an entry as its only reason. 12,797 more have several.

| Ledger | lexbor | html5ever | validator.nu | parse5 |
|---|---|---|---|---|
| [0003](../ledger/0003.md) |  |  |  | 189,458 |
| [0005](../ledger/0005.md) |  |  | 3 |  |
| [0009](../ledger/0009.md) |  |  | 4 |  |
| [0012](../ledger/0012.md) |  | 12,879 | 12,729 | 11,828 |
| [0013](../ledger/0013.md) | 2,357 |  |  |  |
| [0014](../ledger/0014.md) | 3 |  |  |  |
| [0015](../ledger/0015.md) | 122 |  |  |  |
| [0016](../ledger/0016.md) |  | 36 | 37 |  |
| [0017](../ledger/0017.md) |  | 599 |  |  |
| [0018](../ledger/0018.md) |  | 6,110 | 6,309 | 5,836 |
| [0019](../ledger/0019.md) |  | 1,040 |  |  |
| [0020](../ledger/0020.md) |  | 49 |  |  |
| [0021](../ledger/0021.md) |  | 515 |  | 519 |
| [0022](../ledger/0022.md) |  |  | 45,099 |  |
| [0023](../ledger/0023.md) |  |  |  | 140 |
| [0024](../ledger/0024.md) |  |  | 3,564 |  |
| [0025](../ledger/0025.md) |  |  | 0 |  |
| [0026](../ledger/0026.md) |  |  |  | 4,715 |
| [0027](../ledger/0027.md) |  |  |  | 131,480 |
| [0028](../ledger/0028.md) |  |  |  | 3,826 |
| [0029](../ledger/0029.md) |  |  |  | 3,293 |
| [0030](../ledger/0030.md) |  |  | 3,207 |  |
| [0031](../ledger/0031.md) |  | 24 | 1,001 | 1,883 |
| [0032](../ledger/0032.md) |  |  | 688 |  |
| [0033](../ledger/0033.md) |  |  | 281 |  |
| [0034](../ledger/0034.md) | 3 |  | 73 |  |
| [0035](../ledger/0035.md) |  |  |  | 36 |
| [0036](../ledger/0036.md) | 3 |  |  |  |
| [0037](../ledger/0037.md) |  | 19 | 15 |  |
| [0038](../ledger/0038.md) |  |  | 27 |  |
| [0039](../ledger/0039.md) |  |  | 433 |  |
| [0040](../ledger/0040.md) |  |  |  | 6 |
| [0041](../ledger/0041.md) |  | 3,684 |  |  |
| [0042](../ledger/0042.md) |  |  | 5 |  |

Entry 0025 came up in earlier runs only. A run before this one, without entries 0041 and 0042, left one page for each.

**It found a mistake in the spec**, before this campaign: the tree builder did not count a U+000D as whitespace, which a
page can write as `&#13;` ([ledger 0011](../ledger/0011.md)). All other differences are the other parsers'
([ledger](../ledger/README.md) 0012 to 0042).

Six faults put into the tree builder on purpose were each found: `<dialog>` counted as special, nine rounds of the
adoption agency algorithm, four copies of a formatting element, a foster parent that ignores templates, U+000D not
counted as whitespace, and a bookmark that does not move. The texts missed the last two at first, so `&#13;` and the
formatting elements around blocks were added.

### 2026-12-30, tokens, `--seed 20261230 --count 4000000`

6,983,335 texts, with Python 3.13.18. No unexplained difference. html5ever has none at all, in tokens.

| Token | Texts with one |
|---|---|
| characters | 5,563,707 |
| comment | 1,262,108 |
| DOCTYPE | 972,691 |
| start tag | 683,825 |
| end tag | 424,534 |
| processing instruction | 11,222 |

50 of the 51 errors were seen. The other, `surrogate-in-input-stream`, needs a lone surrogate, which UTF-8 does
not have; html5lib-tests has it. The rarest was `missing-end-tag-name`, in 2,247 texts.

Texts whose difference has an entry as its only reason. 181 more have two.

| Ledger | lexbor | validator.nu | parse5 |
|---|---|---|---|
| [0003](../ledger/0003.md), processing instructions | | | 306,794 |
| [0004](../ledger/0004.md), order of duplicate attributes | 185,285 | | |
| [0005](../ledger/0005.md), a final `&#` | | 2,451 | |
| [0006](../ledger/0006.md), an unfinished `<![CDATA[` | | 2 | |
| [0007](../ledger/0007.md), unknown names in attributes | | | 18,416 |
| [0008](../ledger/0008.md), DOCTYPEs named `public` or `system` | 0 | | |
| [0009](../ledger/0009.md), U+0000 in processing instructions | | 915 | |

All 2,084 texts of entry 0008 count for 0004 too, since lexbor also reports the lost identifier as a duplicate
attribute.

Five faults put into the tokenizer on purpose were each found and minimized: no search for repeated attributes
at `=`, a wrong largest code point, upper-case end tags not recognized in `title` (`!</TITLE>>`), `<!-` in a
comment read wrongly, and a search for names that stops one row early (`&mp;`). The random texts missed the
third at first, and end tags in upper case were added to them.
