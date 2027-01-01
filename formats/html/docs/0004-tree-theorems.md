# HTML 0004: The tree builder's spec and the theorem statements

- **Status:** Accepted ([#326](https://github.com/thepolytheist/pruvo/pull/326)). The statements are frozen, and changing one needs a new
  record. The parser is done (section 7), and every statement is proven, the bounds and `trees_ok` in section 8.
  T4a's size and T4b were changed once, on 2027-01-01, for `<selectedcontent>` ([amendment](#amendment-2027-01-01)).
- **Date:** 2026-12-31

## Context

This starts the second milestone of [record 0001](0001-scope.md): the tree of a document or a fragment. As with
the [tokenizer](0002-theorems.md), the spec and the statements are written and reviewed before the parser.

## Decision

### 1. The spec

New modules of `formats/html/spec`, after the tokenizer's:

| Module | What it says |
|---|---|
| `tree` | The nodes, and the ways in which the tree changes |
| `tree_errors` | The parse errors of the tree builder |
| `builder` | The tree builder's memory, and each phrase of the standard as a function |
| `foreign_names`, `quirks` | The names that change in SVG and MathML, and the DOCTYPEs that mean quirks mode |
| `head`, `body`, `adoption`, `table`, `template`, `after` | The 21 insertion modes, one function each |
| `foreign` | The rules for SVG and MathML |
| `document` | The step of the whole parser, the start, the limits, and `spec_characters` and `spec_bytes`, the outcome of any input |

- **An insertion mode reads like the standard's text.** "Parse error. Pop the current node off the stack of open
  elements. Switch the insertion mode to "in head". Reprocess the token" is
  `b.unexpected(t).pop().switch(Mode::InHead).reprocess(t)`, under a comment with the tokens it is for.
- **One machine.** Its memory holds the tokenizer's. If a token waits, the tree builder takes it. Otherwise
  the tokenizer takes one step. So a start tag has changed the tokenizer's state before it reads on.
- **The nodes are one list**, in the order of their creation, and a node is named by its place there. Some are
  outside the tree: the parser takes them out again, as the standard has it, and may still put children in them.
- **Text goes in one character at a time.** The standard collects characters first, which gives the same tree.
- **A fragment** starts with an `html` element that stands for the place where the fragment goes, as in the
  standard. Its children are the result.

### 2. Choices

- **The errors are two lists**, the tokenizer's and the tree builder's, each in order. Only one error of the tree
  builder has a name in the standard. The others get one from the insertion mode and what was wrong, such as
  `in-table/unexpected-start-tag`. It names the mode the tree builder is in, also where that mode uses the
  rules of another.
- **Patching was refused at first**, with `OUT-OF-SCOPE-PATCH`. Since 2027-01-01 it is specified
  ([record 0006](0006-patch-and-select-scope.md), [ledger 0043](../ledger/0043.md)). The statements below and their
  constants did not change.
- **`<selectedcontent>` was refused at first** too, with `OUT-OF-SCOPE-SELECTEDCONTENT`. Since 2027-01-01 it is specified
  ([ledger 0046](../ledger/0046.md)). That changed two statements: see the [amendment](#amendment-2027-01-01).
- **The size of the tree** counts one for each node, attribute, and character of a name, a value or a text, with
  the nodes outside the tree, because they take memory too.
- **The limit on nesting** is on how many elements are open at once. A tree can be deeper than that: in
  `<form><div></form>`, repeated, each round leaves one element open and makes the tree two deeper. A program
  that walks the tree by recursion needs its own limit.
- **After a limit is passed** there is no tree. The limits are looked at after each step, so the largest tree the
  parser holds is one token's work above the limit.

### 3. The spec is total

`interp::whole` proves that every input has an outcome, for documents and all fragments, with scripting on or
off, and with any limits. Along the way it proves what the standard takes for granted, for example:

- the element that a mode pops is there, and the `html` element is never popped;
- "in cell" always has a cell to close, "in template" a template, and "in caption", "in row" and "in table body" what
  they are named after, unless a fragment starts inside one;
- in the mode "text", the tokenizer emits only characters, an end tag or the end of the input;
- a token that is processed again always gets closer to a mode that keeps it.

The last point is the hard one, since the standard says "reprocess the token" in about 30 places. Each time, one
of these goes down: the templates that are open, the elements that are open, or a number given to each mode for the
token. The proof is in `interp/`: `modes` has what each mode promises, and `in_head`, `in_body` and `in_table` prove
it.

### 4. The parser's result

`parse` will take bytes and `parse_characters` characters, both with [`OptionsX`](../parser/src/tree_result.rs):
scripting, the place of a fragment, and the limits. They return a tree, `Limit` or `Unsupported`. `parsed_view` says which
spec outcome a result is.

### 5. The statements

They are in `formats/html/parser/src/tree_theorems.rs`. T4a's size and T4b are shown as they were first stated. The amendment of
2027-01-01 below has them as they are now.

| # | Statement | Form |
|---|---|---|
| T1 to T3 | Memory safety, no panics, termination | Crate checks (`scripts/check-parser.sh`) and Verus |
| | The spec is total | `parse_total`: every input has an outcome. Proven here |
| | A tree is a tree | `trees_ok`: children and parents agree, each node has one place at most, no node is inside itself, and every name has a node |
| T4a (amended below) | Bounded trees | `t4a_size`: a tree is within the caller's limit, and at most `TREE_SIZE_C * (n + 1)^2` for `n` characters or bytes |
| T4a | Limits only stop | `t4a_monotone`: a tree within some limits is the same within larger ones |
| T4b (amended below) | Bounded work | `parse_work`: at most `PARSE_WORK_C * (n + 1) * (n + s + 1)` steps, where `s` is the size that the tree reached |
| T5 | Soundness | `parse_sound`: a tree that is given is the spec's, with its errors |
| T6 | Completeness | `parse_complete`: the converse |
| T7 | Exact agreement | `parse_exact`: the outcome is the spec's |

- **Why the work bound has the tree's size in it.** A token can make the parser look through the open elements, the
  list of formatting elements, and the nodes. If the tree is about as large as the input, the bound is quadratic, as
  record 0001 expected. A page made to give a large tree costs more, up to `n` times that tree, and
  the caller's limit on size cuts it.
- **`n`** has the element that a fragment goes into added, for the work.
- **The two constants** were placeholders at first. The pull request with the proof set them (section 8), and they are
  frozen from then on.
- **The trusted base** is that of record 0002 with the new modules and `parser/src/tree_result.rs`.

### 6. What was tried before the review

As in record 0002, a program turned the spec's Verus text into Rust and ran it.

- **Web Platform Tests**: 3,890 of 3,904 runs give the expected tree. Of the other 14, 6 need a script to run and 8
  are `OUT-OF-SCOPE-SELECTEDCONTENT`, as record 0001 says.
- **Against record 0001's script**: the same trees, quirks mode and errors on 600,000 random inputs, 240,000 of them
  with few names in each, to reach rare cases. The script had been tested against five parsers. Two
  differences came up, and the standard's text settled both for the spec: the script left out a rule for HTML
  4.01's DOCTYPEs, and counted an error too many for some end tags in SVG inside a template.
- **Against the five parsers** of record 0001, on 15,000 random inputs: lexbor gives the same tree on all of them.
- **The statements**: on 63,904 inputs every tree is a tree, has the size it says, and is within `16 * (n + 1)^2`.
- **240 definitions broken at random**: the runs caught all but 29. Of those, 13 change a name in a list, which a
  comparison with the standard's text finds, 2 change how the size counts, 1 is in a function for the parser and 1
  was then caught with an input written for it. The other 12 are in cases that no input found reaches, or make no
  difference.
- **10 faults aimed at totality**, such as a token that is processed again in the same mode: Verus rejected
  every one.

The program and its results are not in the repository. The Web Platform Tests run in CI with the parser, which is
proven equal to the spec (section 7).

### 7. The parser

`parse::parse` and `parse::parse_characters` give the spec's outcome for every input, option and limit: the same tree,
quirks mode and errors, or the same reason for giving none.

| Module of `formats/html/parser` | What it does |
|---|---|
| `nodes`, `words`, `adjust`, `quirks` | The list of nodes; names; what SVG and MathML change; the DOCTYPE's mode |
| `build` | The tree builder's memory, with one method for each phrase that `builder` has in the spec |
| `marker`, `patch` | The names of markers; finding them, and clearing what is between them |
| `modes` | The insertion modes and the dispatcher, one function for each of the spec's |
| `run` | The loop: a step of the tokenizer, then each token that it gave to the tree builder |
| `parse` | The start, for a document or a fragment, and the two entry points |

- **Each method is proven equal to the spec's method of the same name**, and each mode's function to the spec's mode.
  In a mode's proof the methods are only names (`only_compose!` hides what they mean), so it checks that the same
  methods are called in the same order. This keeps 21 modes' proofs small.
- **The run is the machine's run.** Each round is one or more steps of the spec's machine. That nothing is missing on the way,
  and that the loops end, comes from `interp::whole`, the proof of section 3.
- **What it does faster than the spec's text.** It keeps for each node whether it is open and whether it is on the
  list of formatting elements. Tokens are taken as soon as they are there, and are moved, not copied.
- **Steps are counted.** Every operation has a proven bound: a constant times the nodes' size and the number of
  operations so far. How many operations an input can cause is in section 8.
- **Web Platform Tests**: 3,890 of 3,904 runs give the expected tree, and the others are the 14 of section 6. They run in CI.
- **Random inputs**: the compiled parser agrees with record 0001's script on 160,000 of them, 80,000 with few names in each.
- **16 faults put into the parser on purpose**, such as a name left out of a list or a mode that does not change: Verus
  rejected every one.

### 8. The bounds

Most of this is about the spec alone, in new modules of `formats/html/spec/src/interp/`. It adds proofs, and changes no definition.

| Module | What it proves |
|---|---|
| `shape`, `lengths`, `grown`, `grown_adopt`, `grown_patch` | Each phrase of the standard keeps the nodes a tree, and adds a bounded size to it |
| `grown_modes`, `grown_rest` | The same for each insertion mode, foreign content and the dispatcher |
| `weights` | The tokens together are at most three times as large as the input |
| `bounds`, `bounded` | These added up over the run: `trees_ok` and `t4a_size` |
| `limits` | A run within some limits is the same run within larger ones: `t4a_monotone` |

- **No node is inside itself.** A number for each node, larger than that of the node above it, shows it. The adoption
  agency algorithm and foster parenting move nodes, and the numbers still fit, because they also grow along the
  stack of open elements. Only the clones that the algorithm makes need new ones.
- **How large a tree gets.** One turn of the tree builder adds at most 45 times the size of the token and of the
  elements on the list of formatting elements, which it may open again. Both are linear in the input, and so is
  the number of turns. Text inside a table waits, and is counted when it goes in.
- **How often a token is processed.** The modes, the open cells, tables and templates, and `image` give a number
  that goes down each time a token is handed on. A token has at most 34 turns for each unit of its size, counted over the
  whole run.
- **The work**, in `formats/html/parser/src/tally.rs`: the tokens that are left pay for the turns to come. Each turn costs at
  most 456 operations, with 40 for each unit of the token's size and 20 for each character that waits in a table.
- **`TREE_SIZE_C` is 13,800.** The largest that the inputs of section 6 needed is 16.
- **`PARSE_WORK_C` is 75,820,000,000,000.** It is the product of three worst cases that never come together: the
  steps of one operation (20,000), the operations for each character (61,500), and how much one operation
  looks at (61,642). So it says that the work grows with the input times the tree, and not how long it takes.
- **What the loops of the run cost** is counted too, so that every loop adds a step.
- **16 faults put in on purpose**, such as a smaller constant, a token that weighs less, or a cost left out: Verus rejected
  every one.

## Alternatives considered

- **A tree with the nodes inside each other**, instead of a list. Simpler to read as a value, but the standard moves
  nodes, takes them out and still uses them, and keeps them in two other lists.
- **Leaving nodes outside the tree out of the result.** The result would be tidier, but the parser would have to
  renumber the nodes at the end, and the spec with it.
- **A work bound without the tree's size**, such as `(n + 1)^3`. Weaker for the usual page, and it would hide that the
  caller's limit bounds the work.
- **A theorem on the depth of the tree.** It would help programs that walk it by recursion. It can be added
  without changing these statements.

## Consequences

- Fuzzing against the parsers of record 0001 comes next, and the effort record.

## Amendment, 2027-01-01

[Record 0006](0006-patch-and-select-scope.md) added `<selectedcontent>`, which the parser fills with a copy of the chosen
option. A copy can be much larger than the page, and it can be made again and again. So two statements had to change. The
others are as they were, for the larger spec, and so is `TREE_SIZE_C`.

| ID | Before | Now |
|---|---|---|
| T4a, `t4a_size` | The size is within the caller's limit, and at most `TREE_SIZE_C * (n + 1)^2` | Within the limit, and at most `TREE_SIZE_C * (n + 1)^2 + copied`. `copied` is the size of all copies made. It is 0 unless there is a `<selectedcontent>` among the nodes |
| T4b, `parse_work` | At most `PARSE_WORK_C * (n + 1) * (n + s + 1)` steps | At most `PARSE_WORK_C * (n + r + 1) * (n + s + 1)`, where `r` is how often the standard's steps for `select`, `option` and `selectedcontent` elements were taken (`Selects::turns`) |

- **Both numbers belong to the spec.** `copied` and `turns` are counted by the spec itself, in `select`, and the theorem is
  about the run of the spec on the input (`ends_with`). The proof says what they count, and the parser does not report them.
- **A page with none of the three elements has `r = 0` and `copied = 0`**, so its promise is the old one, but for the
  constant. For `copied` this is part of T4a. For `r` it follows from the spec's definitions, and is not a theorem.
- **Why `r` is needed.** When an element leaves the page, or comes into it, the standard looks at each option and
  `<selectedcontent>` in it, and each of them can make a `<select>` copy. The adoption agency algorithm can move the same
  options for every end tag. So the number of these steps is not within a constant times the input.
- **`PARSE_WORK_C` is 379,100,000,000,000**, five times what it was, since one operation may cost 100,000 steps now, and
  not 20,000. It is as loose as before.
- **The run of the steps at the end** ("the end", §13.2.7) counts for the work, and for both numbers.

New in `formats/html/spec/src/interp/` are the modules that prove what the copies do: that the nodes stay a tree (`copies`),
how large they get (`grown_copies`), that the run still ends (`ending`), and that a larger limit changes nothing. The
parser's part is in `build/select.rs`, `kin.rs` and `cuts.rs`.
