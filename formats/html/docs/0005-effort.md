# HTML 0005: The tree builder's effort, beside the tokenizer's

- **Status:** Record of what was measured, for the last item of HTML's [second milestone](0001-scope.md)
- **Date:** 2026-12-31

This stands beside [record 0003](0003-effort.md), which counts the first milestone. [JSON's
record](../../json/docs/0003-effort.md) says how the lines are counted.

## The numbers

The second column is what the tree added to the first, counted with the fix of [ledger 0011](../ledger/0011.md).

| | Tokenizer | Tree builder |
|---|---|---|
| Pull requests | 3 (#315, #317, #322) | 5 (#326, #327, #328, #329 and the fuzzing) |
| From the spec's opened to the last proof's | 23 hours, 21 of them until the spec's merge | 12 hours, 7.5 of them until the spec's merge |
| Rules of the standard | 84 states | 21 insertion modes, and the rules for foreign content |
| Trusted spec, lines | 1,960, and a table of 2,231 names | 3,214 |
| Everything else in the verified crates, lines | 6,393, and 4,576 generated for the table | 28,465, and 6,776 generated for lists of names |
| of these, in `proof fn`s | 664 | 14,903 |
| **Verified lines per trusted spec line** | **3** | **9** |

**The core.** Nothing was added to it. The tree builder is a machine too, whose steps are the tokenizer's tokens, and
uses the layer of [decision 0033](../../../docs/decisions/0033-algorithms-as-machines.md) as it was.

## What it shows

- **The tree costs three times the tokenizer's proof per line of spec, about as much as a grammar.** Record 0003
  expected more than one step at a time to matter. It does: the adoption agency algorithm alone is one of the
  largest modules of the parser.
- **Agreeing with the spec is not the largest part.** That every page has an outcome, that a tree is always a
  tree, and how large it can get are proven of the spec, in 14,859 lines. The parser has 13,606, with its code and its work
  bound. Those proofs need facts about the open elements that hold in every mode.
- **The spec had a mistake that no proof and no test suite could show.** It passed its review, a run against an
  independent script and all 3,904 runs of the Web Platform Tests. Fuzzing found it within a day: the tokenizer and
  the tree builder have different lists of whitespace, and one name stood for both.
- **The references disagree more on trees than on tokens**: 31 new ledger entries, beside 8. lexbor is again the closest to the
  standard.

## What it does not show

- **The scope left things out**: scripts, patching with `<template for>` and `<selectedcontent>` ([scope
  record](0001-scope.md), section 4). Both features came later ([record 0006](0006-patch-and-select-scope.md)).
- **HTML has one implementation**, like the other formats after XML.
- **The hours are of agents' work** and include waiting for reviews.

## Amendment, 2027-01-01: what was left out at first

[Record 0006](0006-patch-and-select-scope.md) added both features that the scope had left out, one pull request for each,
counted as above. Each row is what the part added.

| | Patching (#335) | `<selectedcontent>` |
|---|---|---|
| Trusted spec, lines | 487 | 709 |
| Everything else in the verified crates, lines | 2,642 | 13,418 |
| of these, in `proof fn`s | 901 | 7,309 |
| **Lines per trusted spec line** | **5** | **19** |

- **`<selectedcontent>` cost twice as much per line of spec as the tree.** It is a small algorithm, but it can run wherever a
  node is put into the page, taken out of it or closed. So the proof of nearly every older step had to say what it does to
  the chosen options and the waiting copies.
- **A statement that was frozen had to change**, for the first time. A copy can be larger than any fixed power of the input,
  and the standard can take its steps for options more often than the input is long. Both were seen before the
  statements were written.
- **Nothing in the older spec turned out wrong.** The three new ledger entries are about other parsers.
