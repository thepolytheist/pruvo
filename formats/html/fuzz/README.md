# HTML's differential fuzzing

Section 8 of the [scope record](../docs/0001-scope.md), for the first milestone: the verified tokenizer and
four independent ones read the same texts, and their tokens and errors are compared. The proofs say that the
tokenizer follows the spec. This looks for places where the spec itself, or the trusted code around it, says
something other than the standard.

```bash
scripts/fetch-html5lib-tests.sh
scripts/fetch-html-refs.sh                               # needs git, a C compiler, CMake, Cargo, npm and a JDK
python3 formats/html/fuzz/run.py --seed 7 --count 200000 # and every short text (--no-short skips them)
```

## The tokenizers

| Tokenizer | Driver | Written in | Its errors |
|---|---|---|---|
| `pruvo-html` | [`parser/examples/html_dump.rs`](../parser/examples/html_dump.rs) | Rust, verified | compared |
| lexbor | [`refs/lexbor.c`](refs/lexbor.c) | C | compared |
| html5ever, Servo's | [`refs/html5ever/`](refs/html5ever/src/main.rs) | Rust | sentences, not compared |
| validator.nu, from which Firefox's is translated | [`refs/ValidatorNu.java`](refs/ValidatorNu.java) | Java | sentences, not compared |
| parse5, jsdom's | [`refs/parse5/`](refs/parse5/index.js) | JavaScript | compared |

Their versions are in [PINS.md](../../../PINS.md).

A driver reads one case per line and writes one line for each. A case is four words: what the text is (`data`,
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

## What is compared

- **Tokens** must be the same. An end tag's attributes are left out, since several tokenizers drop them. The
  errors still say that there were some.
- **Errors** must be the same, in order, but for those of single characters in the input
  (`control-character-in-input-stream` and so on), whose place the standard leaves open ([ledger
  0001](../ledger/0001.md)). They are compared as a list of their own.
- **Texts are characters**, not bytes, since the tokenizers differ in how they are given bytes.

## The texts

- **Every short text**: over 15 small alphabets, for tags, attributes, comments, DOCTYPEs, processing
  instructions, character references, CDATA sections and the ends of `title`, `style` and `script`; numbers at
  every edge of the rules for them; and each of the 2,231 names with 28 ways to go on, in text and in an
  attribute.
- **Random texts** of pieces of markup, and small mutations of them and of html5lib-tests' inputs.

A difference is accepted only for a reason in the [ledger](../ledger/README.md). `run.py` takes an entry's cause
out of the text and asks again, and the two must then agree (`LEDGER`). For entries 0004 and 0007, which are
about one error, it compares the answers without that error instead (`other_errors`). Anything else is minimized
and printed, and the run fails.

## Campaigns

### 2026-12-30, `--seed 20261230 --count 4000000`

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
