# HTML 0006: Scope of patching and `<selectedcontent>`

- **Status:** Accepted (#334). Both parts are done; [amended](#amendment-2027-01-01) on one point. Carries out "Later scope" of [record 0001](0001-scope.md).
- **Date:** 2027-01-01

## Context

Two features of the standard make the parser change a part of the page it has already built. Until now a page
that uses either gets an ID and no tree.

**Patching.** A page can leave a hole and fill it later. The standard gained this in August 2026:

```html
<p>Total: <?start name="total">…<?end></p>
<template for="total"><b>42</b></template>     →     <p>Total: <b>42</b></p>
```

**`<selectedcontent>`.** Inside a `<select>`, the browser fills this element with a copy of the chosen option,
so that the closed menu can show the option's picture and markup. The parser itself makes the copy.

Both matter for the reason HTML does: a tool that checks a page and does not know them sees another tree than
the browser. After a patch, text that looked like the inert contents of a template is live in the page.

## Decision

### 1. What is added

Both, as the standard says at the commit that record 0001 pins. `OUT-OF-SCOPE-PATCH` and
`OUT-OF-SCOPE-SELECTEDCONTENT` go away: every page that gave them gives a tree, or a limit. No other page's
tree changes.

The caller gives nothing new, and the limits stay the two there are.

### 2. Patching

- **Markers** are the processing instructions `<?marker name="…">`, and `<?start name="…">` with its `<?end>`.
  Their `name` is read as the DOM Standard says, by the rules of
  [xml-stylesheet](https://www.w3.org/TR/xml-stylesheet/): one mistake in the instruction, and it has no name.
- **Where a template looks**: in the element it stands in, or, directly in `<body>`, in the whole page. The
  first marker in the page's order is the one. If there is none, the template is an ordinary one.
- **What it does**: what stood between `<?start>` and `<?end>` goes, the template's contents are parsed into
  that place, and `</template>` removes the markers.
- **SVG and MathML.** In a hole inside an `<svg>`, the contents are read as SVG, also `<![CDATA[`. A hole in a
  MathML text element, such as `<mi>`, is refused and the template stays ordinary.

### 3. `<selectedcontent>`

- **Which option is chosen** follows from the page alone: the `selected`, `disabled`, `size` and `multiple`
  attributes, and the order of the options. The spec keeps this state for each `<select>`, `<option>` and
  `<selectedcontent>` while it parses. It is not part of the result.
- **When the copy is made**: when an option or a `<selectedcontent>` is put in the page, and when the parser
  has finished an option. With `multiple`, every option is copied, when the `<select>` is finished.
- **What is copied**: the option's contents, without scripts, frames, `<embed>` and `<object>`.
- **In a fragment** the first of these moments does not count, because a fragment is not yet in a page. So
  `<select><option>a</option><button><selectedcontent></button></select>` gets its copy as a page, and none
  through `innerHTML`. The standard says so, and Chrome does so.

### 4. One choice: when the delayed copies run

A few changes do not copy at once but leave it to the browser's queue of small tasks (microtasks), for example
when a patch adds an option to a finished `<select multiple>`. In a browser, the time it runs can depend on
how the page arrives over the network. The spec takes the whole text as arriving at once. In a document the
queue then runs at each `</script>`, as the standard says, and at the end. A fragment is returned before it
runs.

### 5. The cost: copies can be much larger than the page

Patching copies nothing. `<selectedcontent>` does, and the copies multiply when a `<select>` stands inside a
template inside an option: each level doubles the tree. In the trial, 12 levels, 1,285 bytes, gave 36,860
nodes. So the promise of T4a that a tree is "at most quadratic in the input" cannot hold for such pages.

**The caller's limit on the size of the tree already covers this**, since it counts every node made, also
those that a later copy replaces. What changes is the statement beside it:

| Theorem | Now | Proposed |
|---|---|---|
| T4a | The size is within the limit, and at most quadratic in the input | Within the limit, and at most quadratic in the input **plus what was copied**. Without `<selectedcontent>`, the promise is what it was |
| T4b | The work is within a constant times (input + 1) × (input + size of the tree + 1) | The same form if it can be proven. What could break it is moving many options again and again, so this is settled before the statement is written |
| T5 to T7, totality, `trees_ok` | | The same words, for the larger spec |

T4a is a frozen statement, so changing it is part of what this record asks to approve. The constants of both
are set again by the proofs, as before, and need a review then.

### 6. Two parts, patching first

| | Part 1: patching | Part 2: `<selectedcontent>` |
|---|---|---|
| Changes | Where nodes go, the template's start and end tags, and the rules for SVG and MathML | Every place that inserts, moves or closes an element |
| Statements | Only the ID goes | T4a changes, perhaps T4b |
| Ends with | The spec and statements for review, then the proven parser with tests and fuzzing | The same |

Patching comes first because it is the smaller change to the proofs and because it is the one that hides live
markup. HTML's first release waits for both.

Both change existing definitions of the spec. So each spec change comes with a ledger entry and is reviewed,
as `AGENTS.md` asks.

### 7. What stays out

Scripts, shadow roots, the sanitizer and custom elements, as in record 0001. So a `<template for>` with
`shadowrootmode` patches, as the standard says for one that cannot attach a shadow root. Which option is
chosen is not reported, and neither is anything that a user's click would change.

### 8. What was tried

Both features were added to the trial script of record 0001 before this was written.

| Tests | Result |
|---|---|
| Web Platform Tests, trees | 3,898 of 3,904 runs agree, 8 more than before. The other 6 need a script |
| The browsers' own pages for patching: the 40 of 70 that are mostly about parsing, 536 checks | 346 pass when the text is followed, 526 with the one change below. Of the other 10, 9 need a script, and the last was checked by hand |
| The pages for `<selectedcontent>` | Nearly all act through scripts. The results that come from parsing alone agree in the five pages checked by hand |
| Chrome 159, 2,900 random pages and fragments, one chosen option | 47 differ. In 39 an option stands inside a `<selectedcontent>`, where the standard changed after this Chrome. In 8 the page used to compare was in quirks mode |
| lexbor, 6,000 random pages and fragments | 61 differ. Looking at the shortest showed no mistake of ours, but they are not all explained |

The random pages did not try `multiple` or the elements left out of a copy, since Chrome 159 has older rules
for both. Chrome 159 does not patch when asked in the ways tried, and lexbor and html5ever do not either, so
the browsers' pages are the only outside check of it so far.

**The standard and its tests disagree on one point.** If the input ends inside `<template for="…">`, the
standard's text leaves the markers in the page. The tests want them gone: `template-for-eof.html` asks for it,
and 180 checks elsewhere depend on it. The spec will follow the text, as everywhere, with a ledger entry. It
looks like an oversight in the text, and is worth reporting to the standard's editors.

### 9. How it is tested

1. **The Web Platform Tests' tree tests**, in CI. 3,898 of 3,904 runs are to agree.
2. **The browsers' own pages**, with Pruvo's parser in place of the browser's, as in the trial. Their texts
   and expected results become tests in the repository where no script is needed.
3. **The spec against the trial script**, on random pages made of these elements.
4. **Differential fuzzing**: `<selectedcontent>` against lexbor and a pinned Chrome, where their rules are the
   same, with every difference explained. Patching against the script, until a second parser has it.
5. **Nested copies**, wide and deep, at the limit on size.
6. **Mutation checks**, as for the milestones.

It is reached when section 9 of record 0001 holds for it: proofs in CI, tests agreeing, a clean campaign,
every error ID tested, and the effort recorded.

## Alternatives considered

- **Keep refusing both.** Honest, but pages will use them, and a refusal is no help to a sanitizer's user.
- **Only patching.** It would keep T4a as it is. But `<selectedcontent>` is already in browsers, and patching
  is not in the Chrome tried here.
- **A limit of its own for copies**, like YAML's `LIMIT-EXPANSION`. The limit on size already stops them, and
  a second number is one more for the caller to choose.
- **Follow the tests at the end of the input.** The text is what the theorems are about. If the standard
  changes, moving the pin brings it in.
- **Wait until patching is older.** It may still change. A change is then a pull request that moves the pin,
  with a ledger entry, as record 0001 already provides.

## Consequences

- Records 0001 (section 4) and 0004, the claims, the traceability table and the README change with the pull
  requests that carry this out.
- The DOM Standard (`b86566b9cb3a6bd21feaf0ebc9e8c61a78f68111`) and xml-stylesheet (second edition) become
  sources of the spec, for the names of markers.

## Amendment, 2027-01-01

Section 7 says that a `<template for>` with `shadowrootmode` patches, "as the standard says". **That is wrong.** In the
standard's text, a template whose `shadowrootmode` is `open` or `closed` and that cannot attach a shadow root is
inserted as an ordinary template, and its `for` is not looked at. The tests want it to patch. So this is a second point
where the text and the tests disagree, and the spec follows the text, as on the first
([ledger 0045](../ledger/0045.md), beside [0044](../ledger/0044.md)). Another value of `shadowrootmode` counts as
none, and the template patches.

The counts in section 8 were taken with the trial script before this was found. The 8 checks of
`template-for-shadowrootmode-not-attached.html` are not met by the text, and the other pages' results are the same.

### Part 2

**The statements.** T4a changed as section 5 proposed. T4b could not keep its form, for the reason given there: moving many
options again and again. It counts those moves now. Both are in [record 0004](0004-tree-theorems.md#amendment-2027-01-01).

**The tests of section 9:**

| Check | Result |
|---|---|
| Web Platform Tests, trees | 3,898 of 3,904 runs agree. The other 6 need a script |
| The spec, run as a program, against the parser | The same trees and errors on 226,000 random pages and fragments, of which 64,000 had an `<option>` and a `<selectedcontent>` |
| Chrome 159, 3,778 random pages and fragments with a `<selectedcontent>` and no option or `<select>` inside one | 59 differ, all where the standard changed after this Chrome ([ledger 0047](../ledger/0047.md)) |
| Chrome 159, the 112 texts of `parser/tests/selects.tsv` | 15 differ for that reason, one for `size="0"` ([ledger 0049](../ledger/0049.md)), and 10 because it does not patch |
| Faults put into the parser on purpose | Verus rejected all 29 |
| Changes of a line of the spec's `select`, by chance | Of 75, 58 change a tree of `selects.tsv`. For 7 of them, texts were added, since only random pages or reading had shown them. The other 17 change only the count of turns, which the proofs fix, or, as far as reading them shows, a case that cannot come up |
| lexbor, in the campaign of [the fuzzer](../fuzz/README.md#campaigns) and on 12,000 random pages about `<select>` | Every difference explained ([0047](../ledger/0047.md), [0048](../ledger/0048.md)) |
