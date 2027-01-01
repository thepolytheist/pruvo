# HTML 0001: Scope and milestones

- **Status:** Accepted ([#312](https://github.com/thepolytheist/pruvo/pull/312)); amended on 2026-12-31 ("Later scope"). Carries out [decision 0016](../../../docs/decisions/0016-format-roadmap.md), which
  asks each format for a scope record.
- **Date:** 2026-12-29

## Context

HTML is the fifth format, and the first that is not a grammar. Its standard describes a machine: a
tokenizer of 84 states feeds a tree builder of 21 insertion modes, plus rules for SVG and MathML inside
HTML. Three things follow:

- **Nothing is rejected.** Every input gives a tree and a list of parse errors. So the claim to prove is not
  "accepts exactly the valid texts" but "builds exactly the standard's tree".
- **The two halves are one machine.** After `<title>` or `<script>`, the tree builder changes the
  tokenizer's state, and `<![CDATA[` is read differently inside SVG.
- **The standard moves.** It has no versions. Since the review draft of July 2026 it has gained markup that
  patches earlier parts of the page (`<template for>`) and a sanitizer that runs while parsing.

HTML matters because parsers that disagree are a security problem. A sanitizer reads one tree, the browser
builds another, and a script gets through. A
[2024 study](https://casa.rub.de/forschung/publikationen/detail/parse-me-baby-one-more-time-bypassing-html-sanitizer-via-parsing-differentials)
bypassed all but two of 11 sanitizers this way.

The nearest work found is [hognose](https://github.com/gersh/hognose), a browser written in the verified
language Rattle. Its HTML parser is proven to end without a panic. Its README says that agreement with the
standard is tested and not proved. That proof is what Pruvo would add.

## Decision

### 1. The standard

The WHATWG HTML Standard at commit `dfb63a41172a0a91253f9165cf6db69cd6a396ca` of
[whatwg/html](https://github.com/whatwg/html) (2026-12-21), §13.2 (parsing), §13.4 (fragments) and §13.5
(the 2,231 named character references).

The pin does not follow the standard. Moving it is a pull request of its own, with a ledger entry for each
change that alters a tree or an error.

### 2. Two milestones

| | Milestone 1: tokens | Milestone 2: the tree |
|---|---|---|
| Standard | §13.2.5, with the input stream of §13.2.3.5 and the character references | §13.2.4 and §13.2.6, §13.4 |
| Gives | The tokens and their errors, from a given starting state | The document, or the fragment that `innerHTML` would give, with its errors |
| Size of the result | Linear in the input | Quadratic in the worst case, and the copies of `<selectedcontent>` (section 5) |
| Tests | html5lib-tests: 7,046 runs | Web Platform Tests: 3,904 runs |

Tokens come first because they are the smaller half, can be tested alone, and are where the new algorithm
layer (section 6) gets its first use. **Tokens alone are not a safe way to read a page**, since a real parse
needs the tree builder to switch the tokenizer's state. The first milestone says so where a caller will see
it.

Milestone 2 leaves out no kind of element. Decision 0016 expected to start without `<template>`, SVG and
MathML. But sanitizer bypasses often use exactly these, and the trial (section 7) had them from the start.

### 3. What the parser is given

- **Characters**, or **bytes** that the caller says are UTF-8. Ill-formed bytes become U+FFFD and a leading
  byte order mark is dropped, as the Encoding Standard says.
- **Whether scripting is on.** This changes how `<noscript>` is read. No script ever runs.
- **For a fragment**, the element it goes into: its namespace, name and attributes, whether it is in a
  `<form>`, and its document's quirks mode.
- **Limits** on nesting and on the size of the tree.

### 4. The outcome

| Outcome | When |
|---|---|
| The tree, the quirks mode and the errors | Always, except below |
| `LIMIT-NESTING-DEPTH`, `LIMIT-TREE-SIZE` | A limit of the caller's is passed. The standard allows limits (§13.2.6) |
| `Unsupported`, with an ID | The input uses a feature this parser leaves out and whose effect on the tree it cannot give. There is no tree, so no caller mistakes a different tree for the standard's |

One thing is `Unsupported`:

- **`OUT-OF-SCOPE-ENCODING`:** bytes that start with a UTF-16 byte order mark, which overrides what the
  caller said.

Two more went away on 2027-01-01, when what they stood for was added
([record 0006](0006-patch-and-select-scope.md)): `OUT-OF-SCOPE-PATCH`, for a `<template for="…">` that might patch the tree
([ledger 0043](../ledger/0043.md)), and `OUT-OF-SCOPE-SELECTEDCONTENT`, for a `<selectedcontent>` inside a `<select>`, which
the browser fills with a copy of the chosen option ([ledger 0046](../ledger/0046.md)).

**Errors.** The standard names 52 errors, and those of the tokenizer are reported by these names, in order.
The tree builder's errors mostly have no name, so each place that raises one gets an ID made from its
insertion mode and case. The standard gives errors no position, so the theorem says nothing of positions.

### 5. The cost

**A small page can give a large tree.** An unclosed `<b>` is opened again in each following paragraph, so
200 different `<b>` tags and then 200 paragraphs, 2,493 bytes, give 40,605 nodes. The standard requires this.
Hence the limit on the size of the tree: a caller that sets it has a bound on memory.

In the trial, work grew with the square of the length on every bad case tried. That was before
`<selectedcontent>` was added, whose copies can double the tree again and again
([record 0006](0006-patch-and-select-scope.md), section 5). The bounds that are proven count the size of these
copies, and for the work also the size of the tree and how often the steps for `<select>` run
([record 0004](0004-tree-theorems.md), amendment). Only the limit on the size cuts them for every page.

### 6. The specification and what is proven

**The algorithm layer** that decision 0016 asks for (section 3, item 2) comes first, with its own decision
record ([0033](../../../docs/decisions/0033-algorithms-as-machines.md)): a state, one function for each tokenizer state and each insertion mode, written step for step from
the standard, and the run of these functions over the input. It goes in `core/`, trusted, and changes nothing there.

There is one implementation, the parser, and these theorems:

- T1 to T3: no unsafe code, no panics, termination;
- **the spec is total:** the run ends for every input, and what the standard asserts on the way holds;
- T4a and T4b: the tree is within the limit, and the work within the bound of section 5;
- T5 to T7: for every input the parser gives the spec's outcome: the tree and the same errors, the limit, or
  `Unsupported`.

JSON, TOML and YAML also needed a theorem that a text has one reading. A machine has one run, so HTML does
not.

The layout is that of the other formats: `formats/html/spec/` (`pruvo-html-spec`), `formats/html/parser/`
(`pruvo-html`), `fuzz/`, `docs/` and `ledger/`.

### 7. The trial

The scope was tried as a script before it was written down. For the tokenizer, a program reads the states
out of the standard's own text and carries out its sentences; five states need steps written by hand. The tree
builder is written by hand from the text.

| Suite | Runs | Agree | The rest |
|---|---|---|---|
| html5lib-tests, tokens | 7,046 | 7,046 | |
| The same, error names in order | 7,046 | 7,045 | One input with two errors at one character. The suite puts the input stream's error first, and so will the spec |
| Web Platform Tests, trees | 3,904 | 3,890 | 6 need a script to run; 8 fill a `<selectedcontent>`. These 8 agree since that was added, so 3,898 do now |

The Web Platform Tests list errors, but informally: the number of errors differs in 869 of the 3,890 runs. So the
tree builder's error IDs rest on review and proof, and not on a suite.

The same tests and random pages were then given to five parsers. The numbers are inputs on which each parser
differs, from the suite's expected tree on the left, and from the script on the right:

| Parser | Web Platform Tests (3,898) | Random pages and fragments (300,000) |
|---|---|---|
| lexbor, main branch | 0 | 1 |
| html5ever, main branch | 22 | 793 |
| validator.nu, main branch | 191 | 23,341 |
| parse5 8.1.1 | 261 | 34,951 |
| html5lib (Python) 1.1 | 641 | 61,355 |

Another 300,000 random inputs without processing instructions gave lexbor one more difference. In both, the
text is clear and lexbor departs from it: it takes an SVG `<rtc>` for the HTML one, and it closes a
`<colgroup>` at a misplaced DOCTYPE. Most of validator.nu's differences come from processing instructions,
which HTML gained in June 2026, and most of parse5's from those and the 2025 rules for `<select>`.
The random inputs do not use the features of section 4 that are left out.

### 8. How it is tested

1. **html5lib-tests** at `c5495c539ca8a79c3c5107f5f14010bcff9a35d5`. Of the 7,046 runs, 4 have a lone
   surrogate in the input, which neither UTF-8 nor Rust's strings can hold, and are left out. So are its 4
   further tests of XML output, which are not in that number.
2. **Web Platform Tests**, `html/syntax/parsing/resources/`, at `78a1eea8e20fdf58c2ab1064f68964bd1837fefb`.
   The tree tests moved there from html5lib-tests in June 2026.
3. **The spec against the standard's text**: the trial's program runs beside the spec's tokenizer, so that a
   slip in copying a state shows.
4. **Differential fuzzing** against the parsers of section 7, each pinned by the pull request that first
   uses it.
5. **Mutation checks**: each proof is seen to fail on a parser broken on purpose.

### 9. A milestone is reached when

- its proofs pass in CI, with an empty allowlist;
- its suite agrees, with every exception named here or in the ledger;
- one fuzzing campaign ends with no untriaged disagreement;
- every error ID and outcome ID has a test that names it;
- its effort is recorded beside the other formats', with how much of the core was reused.

## Out of scope

- **Running scripts**, and `document.write`.
- **Guessing the encoding**, `<meta charset>`, and encodings other than UTF-8.
- **Shadow roots.** `<template shadowrootmode>` stays an ordinary template, as it does with `innerHTML`.
- **The built-in sanitizer**, and custom elements.
- **State that is not in the tree**, such as which form a control belongs to.
- **Writing HTML.** It matters for sanitizers, which parse, clean, write and are parsed again, so it is the
  natural next record after milestone 2.
- **A C interface, a command line and speed targets.**

Each needs its own record.

### Later scope

Decided by the maintainer on 2026-12-31, when milestone 2's spec was merged: **patching** (`<template for="…">`) and
**`<selectedcontent>`** are to be added after milestone 2, each with a record. Until then they give the IDs of
section 4. Running scripts stays out. [Record 0006](0006-patch-and-select-scope.md) has the scope of both. Both are done.

## Alternatives considered

- **Tokens and tree in one milestone.** Only the whole is useful to most callers. But it would put a new
  layer, the largest spec so far and its proof into one step, with nothing to check until the end.
- **Pin the review draft of July 2026.** It is a published snapshot and has neither patching nor the
  sanitizer. But it lacks later fixes to the parser, and the current test suites follow the newer text.
- **Give a tree with `<selectedcontent>` left empty.** More pages would get a tree, but not the standard's,
  and the caller could not tell. The ID lets a caller decide, and the feature can be added later.
- **Support patching.** It is part of the standard, but only months old, and the test files used here have
  no case for it.
- **Write HTML as a grammar.** Rejected in decision 0016: the spec would no longer follow the standard's form.

## Consequences

- HTML's ledger is `formats/html/ledger/`, numbered from 0001, with the classes of `formats/xml/ledger/`.
- `AGENTS.md`'s rule "one `spec fn` per numbered production" becomes, for HTML, one per tokenizer state and
  insertion mode.
- The standard, the suites and the parsers are pinned in `PINS.md` by the pull requests that first use them.
