# HTML 0003: The tokenizer's effort, beside the other formats'

- **Status:** Record of what was measured, for [decision 0016](../../../docs/decisions/0016-format-roadmap.md),
  section 1, and the last item of HTML's [first milestone](0001-scope.md)
- **Date:** 2026-12-30

[JSON's record](../../json/docs/0003-effort.md) says how these numbers are counted and what they leave out.
HTML should show whether the method works for a standard that is an algorithm and not a grammar.

## The numbers

HTML is counted at `1090d31`, the tokenizer's commit in #317. The other columns are those of their records.

| | JSON | TOML | YAML, reading | HTML, tokenizer |
|---|---|---|---|---|
| Pull requests | 4 | 2 | 3 | 3 (#315, #317 and the fuzzing) |
| From the spec's opened to the parser's | 9 hours, with JSON's fuzzing | 4 hours | 4.5 hours | 23 hours, 21 of them until the spec's merge |
| Rules of the standard | 22 grammar rules | 74 | 120 | 84 states |
| Trusted spec, lines | 523 | 1,241 | 1,980 | 1,960, and a table of 2,231 names |
| Everything else in the verified crates, lines | 5,134 | 12,484 | 29,190 | 6,393, and 4,576 generated for the table |
| of these, in `proof fn`s | 2,743 | 6,541 | 16,657 | 664 |
| **`proof fn` lines per rule** | **125** | **88** | **139** | **8** |
| **Verified lines per trusted spec line** | **10** | **10** | **15** | **3** |

**The core.** HTML added one trusted module, algorithms as machines (`machine.rs`, [decision
0033](../../../docs/decisions/0033-algorithms-as-machines.md), #314). It uses the UTF-8 decoder and one function
of its proof (`utf8.rs`, `decode.rs`), and nothing of the grammar layer but `str`.

## What it shows

- **An algorithm costs much less proof than a grammar.** A grammar says which texts match, and most of the
  proof is that the parser finds the match and that there is no other. A machine says what to do next. Each
  state of the tokenizer is proven to do what the spec's state does, mostly with no help, and one induction
  makes that the whole run.
- **What was left to prove is what the standard leaves to the reader.** The largest pieces are that every
  input has an outcome, that a name can be found by halves, and that a repeated attribute is found in time
  proportional to its length.
- **A large table is a cost of its own.** The proof that 2,231 names are in order is generated, and is most of
  the time that Verus takes on the spec.
- **The spec is where a mistake would be**, more than for a grammar, since the parser is so close to it. That is
  why it was run, before its review, against the standard's own text ([record 0002](0002-theorems.md),
  section 5), and why this milestone compares it with other tokenizers.

## What it does not show

- **Only the tokenizer is done.** The tree builder changes a tree in place and looks far back in it. Its proof
  will need more than one step at a time.
- **HTML has one implementation**, like the other formats after XML.
- **The hours are of agents' work** and leave out the scope record (#312) and the core's machine (#314), which
  took two hours before the spec, waiting included.
