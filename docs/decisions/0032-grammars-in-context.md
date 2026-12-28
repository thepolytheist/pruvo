# 0032: Grammars that see the text around a match

- **Status:** Accepted ([#297](https://github.com/thepolytheist/pruvo/pull/297)). Settles [decision
  0016](0016-format-roadmap.md)'s item 3 (section 3) for YAML,
  as YAML's [scope record](../../formats/yaml/docs/0001-scope.md) says in section 6.
- **Date:** 2026-12-28

## Context

A production in Pruvo is a set of strings: `cat(a, b)` holds of a string that splits into one in `a` and
one in `b` ([decision 0003](0003-grammar-encoding.md)). It cannot ask what comes before or after the
string. That was enough for XML, JSON and TOML. YAML 1.2.2 §4.1 has five notations that do ask:
`[ lookahead = A ]`, `[ lookahead ≠ A ]`, `[ lookbehind = A ]`, `<start-of-line>` and `<end-of-input>`.
Section 3 of YAML's scope record adds more lookaheads, to leave each text one reading.

YAML's productions also need a trace, as XML's entity expansion does ([decision
0006](../../formats/xml/docs/0006-entity-expansion.md)): what a scalar's text is depends on which production matched each
character, and a tree has to come out.

## Decision

A new trusted module, `core/src/context.rs`. No existing definition changes, and XML, JSON and TOML do
not use it.

1. **A production is a `Part`**: a predicate over the whole text `t`, a start `i`, an end `j`, and the
   trace `o` that the characters from `i` up to `j` emit. Lookahead is then an ordinary definition.
2. **One combinator per notation of §4.1.** They are named `g_cat`, `g_alt` and so on, so that they read
   like `grammar.rs`'s, and XML's `traced.rs`'s `t_cat`.
3. **They say which stretches match, by any split.** `A | B` does not prefer `A`, and `A*` is not greedy.
   Where a format needs greed, the production says so with `g_not_ahead`. YAML's scope record lists where.
4. **`g_until(stop, a)` cuts the text** at the first position where `stop` holds, for all of `a`. A YAML
   document stops at a line that starts with `---` or `...` ([206], [207]). Inside, that line does not
   exist: lookahead cannot see it, and the end of the input is there.
5. **`g_some(f)` is `f(m)` for some `m`**, which is how §4.2 defines a production with a free parameter.
   Parameters themselves need nothing new: a production with parameters is a function that returns a
   `Part`.
6. **No matcher.** Item 3 expected matcher tables for each position and indentation. They would serve a
   reference checker, and YAML has one implementation, its parser (item 11).

## What is proven

`core/src/interp/context.rs` proves that the combinators for strings, characters, `A B`, `A | B`, `A - B`,
`A?`, `A*` and `A+` match, on any stretch of any text, exactly what those of `grammar.rs` match on its
characters. So the two notations cannot drift apart where they overlap. Lookahead, lookbehind, `g_until`
and the order of the trace have worked examples, each with a case that must hold and one that must not.
Each of these was seen to fail with its definition broken on purpose, and so was `A*`.

Point 4 was tried with the scope record's script. Cutting the text gives the same readings as forbidding a
match to go past the line, on the YAML test suite and on the 8,847 random texts of the trial that contain
`---` or `...`.

## Alternatives considered

- **Extend `grammar.rs`.** Every production of XML, JSON and TOML would get arguments it ignores, and the
  proofs over them would have to be redone.
- **Put it in YAML's spec.** Nothing else needs it today. But it knows nothing of YAML, and HTML's
  character references need lookahead too.
- **Move XML's `traced.rs` to the core and add positions to it.** XML's proofs use it as it is.
- **Preferred choice and greedy repetition as the meaning of `|` and `*`.** That is closer to §4.1's
  wording, but as printed the productions then reject valid YAML (scope record, section 3).

## Consequences

- `context.rs` is held to the rules for the spec in `AGENTS.md`, as `grammar.rs` and `utf8.rs` are, and
  `scripts/check-pr-review.py` asks for a human review of any change to it.
- YAML's spec is the next pull request.
