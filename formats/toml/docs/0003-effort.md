# TOML 0003: The effort, beside XML's and JSON's

- **Status:** Record of what was measured, for [decision 0016](../../../docs/decisions/0016-format-roadmap.md),
  section 1, and the last item of TOML's [first milestone](0001-scope.md)
- **Date:** 2026-12-27

[JSON's record](../../json/docs/0003-effort.md) says how these numbers are counted and what they leave
out. It also says what a third format should show: whether the effort per rule stays down on something
less simple than JSON, and whether the shared core carries more of it.

## The numbers

TOML is counted when its fuzzing was added, at `cfe8f46` (#286). XML's and JSON's columns are those of
JSON's record.

| | XML | JSON | TOML |
|---|---|---|---|
| Pull requests, spec and its validation | 131 | 2 | 2 (#283, and the one that adds this record) |
| Pull requests, parser | 74 | 2 | 1 (#286) |
| From the first of them opened to the parser's | 24 days | 9 hours, with JSON's fuzzing | 4 hours, 2.5 of them until the spec's merge |
| Grammar rules (`p_` functions) | 73 | 22 | 74 |
| Rule IDs | 26 | 7 | 8 |
| Trusted spec, lines | 4,253 | 523 | 1,241 |
| Everything else in the verified crates, lines | 168,010 | 5,134 | 12,484 |
| of these, in `proof fn`s | 83,833 | 2,743 | 6,541 |
| `proof fn`s | 3,243 | 138 | 334 |
| **`proof fn` lines per grammar rule** | **1,148** | **125** | **88** |
| **Verified lines per trusted spec line** | **40** | **10** | **10** |

`toml.abnf` has 107 rules. The spec has fewer `p_` functions, because it writes several of the smallest
rules in place.

**The core.** TOML changed nothing in the trusted part of `pruvo-core`, the grammar combinators and UTF-8
decoding, and uses both. Of the proofs there:

- it uses three modules that JSON's crates had first and TOML moved to the core: joining and splitting
  lists (`lists.rs`), positions in a text (`pos.rs`, with five lemmas added) and the UTF-8 decoder
  (`decode.rs`);
- it uses nothing of the generic matcher (`wends.rs`) or the nesting lemmas (`depth.rs`), as JSON.

## What it shows

- **The effort per rule stayed down**, on a format with as many grammar rules as XML's. So most of the
  distance between XML and JSON was not the size of the grammar.
- **What cost most is not the grammar.** The largest proofs are of the table rule, which no grammar
  states: that changing one table in a flat list is the spec's change to the whole document, and that
  finding a name takes logarithmic work whatever the names are.
- **The shared core grew by use.** What JSON's proofs needed and TOML's needed too is now in one place.
  It is still small: a few hundred lines.

## What it does not show

- **TOML has one implementation**, like JSON. XML has two.
- **TOML has nothing like XML's entities.** Its values are as large as its text, so no budget is needed.
  YAML's aliases will need one, and its productions take parameters.
- **The hours are of agents' work** and leave out the scope record (#279), which had tried the table rule
  against four parsers before the spec was written.
