# JSON 0003: The effort, beside XML's

- **Status:** Record of what was measured, for [decision 0016](../../../docs/decisions/0016-format-roadmap.md),
  section 1, and the last item of JSON's [first milestone](0001-scope.md)
- **Date:** 2026-12-27

Plan §8.3 asks how long the full pipeline takes the second time. JSON is much smaller than XML, so
decision 0016 asks for three numbers and not only a total: pull requests, proof lines per grammar
rule, and how much of the core was reused unchanged.

## The numbers

XML is counted at the end of its Phase 3 (`35d7647`, #217), before the speed work, and JSON at
`caad503` (#273), which has all of its proofs.

| | XML | JSON |
|---|---|---|
| Pull requests, spec and its validation | 131 (#3 to #133) | 2 (#266; #276, the fuzzing) |
| Pull requests, parser | 74 (#144 to #217) | 2 (#270, #273) |
| From the first of them opened to the last | 2026-11-28 to 12-22 | 9 hours on 2026-12-27, about 6 of them waiting for a merge |
| Grammar rules (`p_` functions) | 73 | 22 |
| Rule IDs | 26 | 7 |
| Trusted spec, lines | 4,253 | 523 |
| Everything else in the verified crates, lines | 168,010 | 5,134 |
| of these, in `proof fn`s | 83,833 | 2,743 |
| `proof fn`s | 3,243 | 138 |
| **`proof fn` lines per grammar rule** | **1,148** | **125** |
| **Verified lines per trusted spec line** | **40** | **10** |

Lines leave out comments and blanks. `scripts/proof-lines.py` counts them, and with a checkout of
`35d7647` as its argument it gives XML's. JSON also needed two pull requests of preparation, the scope
(#260) and the shared core (#264).

**The core.** JSON changed nothing in what it took from `pruvo-core`, and added one trusted module
there, UTF-8 decoding (`utf8.rs`), which XML's encoding layer now reads too. What it took is small:

- the grammar combinators, all it needed for its 22 rules;
- 4 of the 52 lemmas (`cat_split`, `lemma_cat_at`, `lemma_star_class`, `lemma_plus_class`);
- none of the generic matcher (`wends.rs`) or the nesting lemmas (`depth.rs`).

## What it shows

- **The effort per rule fell by about nine times**, and not only the total.
- **The code reused is not why.** The proofs JSON took from the core are a few dozen lines. What
  carried over is the method: the combinators, one contract per outcome, statements frozen before
  their proofs, ghost costs, the ledger, checks that each proof can fail, and a fuzzer built on the
  same idea of a lossless comparison.

## What it does not show

These all make JSON's numbers smaller, and nothing here separates them from the gain in method:

- **JSON is simpler per rule.** Its grammar is read in one pass with one character of look-ahead.
  Most of XML's proofs are about what JSON does not have: entities and their expansion, attribute
  defaults, the document type declaration and namespaces.
- **XML has two implementations**, the spec's checker (`formats/xml/spec/src/interp/`, 75,399 lines) and the
  parser (92,611). JSON has only the parser (decision 0016). Against XML's parser alone, whose proofs
  also use the checker's lemmas, the `proof fn` lines per rule are 601 to JSON's 125.
- **XML found the method.** Its count includes what was tried and replaced.
- **Pull requests differ in size**, and the days are of agents' work and a person's review together.

So this is evidence that a small format now takes hours and not weeks. It is not yet evidence about a
large one, where the generic matcher and the core's nesting lemmas would be tested. The third format's
record should weigh that (decision 0016, section 1).
