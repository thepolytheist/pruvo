# YAML 0003: The effort, beside the other formats'

- **Status:** Record of what was measured, for [decision 0016](../../../docs/decisions/0016-format-roadmap.md),
  section 1, and the last item of YAML's [first milestone](0001-scope.md)
- **Date:** 2026-12-28

[JSON's record](../../json/docs/0003-effort.md) says how these numbers are counted and what they leave
out, and [TOML's](../../toml/docs/0003-effort.md) says what YAML should show: what a grammar with
parameters costs, where one part of a text cannot be read without its surroundings.

## The numbers

YAML is counted at `bdc73ff`, the parser's commit in #307. The other columns are those of their records.

| | XML | JSON | TOML | YAML |
|---|---|---|---|---|
| Pull requests, spec and its validation | 131 | 2 | 1 | 2 (#298; the fuzzing) |
| Pull requests, parser | 74 | 2 | 1 | 1 (#307) |
| From the spec's opened to the parser's | 24 days | 9 hours, with JSON's fuzzing | 4 hours | 4.5 hours, half an hour of it until the spec's merge |
| Grammar rules (`p_` functions) | 73 | 22 | 74 | 120 |
| Rule IDs | 26 | 7 | 8 | 7 |
| Trusted spec, lines | 4,253 | 523 | 1,241 | 1,980 |
| Everything else in the verified crates, lines | 168,010 | 5,134 | 12,484 | 29,190 |
| of these, in `proof fn`s | 83,833 | 2,743 | 6,541 | 16,657 |
| `proof fn`s | 3,243 | 138 | 334 | 722 |
| **`proof fn` lines per grammar rule** | **1,148** | **125** | **88** | **139** |
| **Verified lines per trusted spec line** | **40** | **10** | **10** | **15** |

The standard has 211 productions. 43 more functions of the spec are productions that refer to themselves,
written with the reference as a parameter (`_with`). With them there are 102 lines for each rule, and
82 for TOML's, which has 6.

**The core.** YAML added one trusted module, the combinators that see the text around a match
(`context.rs`, [decision 0032](../../../docs/decisions/0032-grammars-in-context.md), #297), and changed
nothing that was there. It uses the UTF-8 decoder and its proof (`utf8.rs`, `decode.rs`). It uses nothing of
the generic matcher (`wends.rs`), as JSON and TOML.

## What it shows

- **The effort per rule went up, but not by much.** YAML has the largest grammar so far, and most of its
  productions depend on indentation and context. It took about 1.6 times TOML's lines for each rule.
- **What cost most was one place where many rules meet.** The two largest modules, `mflow.rs` and `mblock.rs`,
  decide after each token what may still follow in a flow or a block collection.
- **One proof idea served two theorems.** The parser goes step by step over the grammar's possible
  continuations (`run.rs`). That a text has at most one reading (`stream_unique`) is an induction over the same
  steps.
- **Trying the grammar before writing it down paid off.** The trial for the scope record found the slips in the
  printed productions and most of the texts with two readings. Running the spec on the test suite found one more
  ([ledger 0008](../ledger/0008.md)), and the proof and the fuzzing found none.

## What it does not show

- **Only the first of YAML's two parts is done.** Which scalars are numbers, which keys are equal and what
  aliases copy, with a bound on it, is part 2 (scope record, section 2), which
  [record 0006](0006-values-effort.md) counts.
- **YAML has one implementation**, like JSON and TOML. XML has two.
- **The hours are of agents' work** and leave out the scope record (#295) and the core's combinators (#297),
  which took another two hours before the spec, waiting included.
