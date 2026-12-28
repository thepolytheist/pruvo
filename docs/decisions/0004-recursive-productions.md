# 0004: Recursive productions, by nesting depth

- **Status:** Accepted on merge
- **Date:** 2026-11-29
- **Plan step:** Phase 1, step 2 (plan §4)

## Context

The grammar combinators of [decision 0003](0003-grammar-encoding.md) describe regular
languages: a production is a `Lang` built from literals, classes, `cat`, `alt`, `minus`,
`opt`, `star` and `plus`. Productions [47]–[50] of §3.2 are recursive. A content particle
[48] `cp` can be a [49] `choice` or [50] `seq`, and both contain `cp`:

```text
cp     ::= (Name | choice | seq) ('?' | '*' | '+')?
choice ::= '(' S? cp ( S? '|' S? cp )+ S? ')'
seq    ::= '(' S? cp ( S? ',' S? cp )* S? ')'
```

A spec function cannot call itself through a closure, and a recursive definition by
string length would need a guard (`t.len() < s.len()`) that is not in the W3C text. The
recursion has to be written some other way, so that a reviewer can still check it against
the text symbol for symbol.

[39] `element` (an element contains content, which contains elements) will meet the same
problem.

## Decision

**Recursion is written by nesting depth.** For a recursive production:

1. Transcribe each production with the combinators as before, but with the recursive
   reference as a parameter: `cp_with(cp)`, `choice_with(cp)`, `seq_with(cp)` in
   `formats/xml/spec/src/element_decl.rs` are [48], [49] and [50] exactly as written, with `cp` passed
   in.
2. Define the language at each depth: `cp_at(0)` is empty, and `cp_at(d + 1)` is
   `cp_with(cp_at(d))`.
3. The production is every depth together: `p_cp()` holds of `s` when `cp_at(d)` does for
   some `d`. The productions that use it plug it in: `p_choice() = choice_with(p_cp())`,
   `p_seq() = seq_with(p_cp())`.

This is the least fixpoint of the production, the standard meaning of a recursive
grammar rule: a string is a content particle exactly when a finite derivation produces it,
and `cp_at(d)` is the strings with derivations at most `d` deep.

**The fixpoint is proven, not assumed.** `interp::element_decl::lemma_cp_fixpoint` proves
`p_cp()(t) == cp_with(p_cp())(t)` for every `t`: the union over depths satisfies [48] as
written. A reviewer can check `cp_with` against the W3C text and rely on that theorem for
the rest.

**Checkers use a depth bound.** `p_cp` quantifies over every depth, so a checker needs a
bound. Every level of nesting inside a content particle sits inside a `(`, so a content
particle with `p` `(` characters is in `cp_at(p + 1)` (`lemma_cp_at_bound`). The proof
replaces the inner `cp` on strings with fewer `(` (`sub_upto` and its lemmas for each
combinator) and uses that `cp_at` grows with depth (`lemma_cp_at_mono`). For an input `s`,
`lparens(s) + 1` is therefore enough for every part of `s` (`lemma_cp_in_input`).

The checker builds a table: for every start position in the input, the ends of `cp_at(d)`,
for `d = 1, 2, ...`, each level computed from the one below with the generic matcher of
decision 0003. The table at depth `lparens(s) + 1` is the `cp` operand of [47], [49] and
[50] and of everything that contains them.

To let a table be an operand, the matcher's contract for operands now covers one input at
a time (`ends_fn_at(f, s, l)`, replacing `ends_fn(f, l)`): combinators only call their
operands on the input they were given. Named ends functions satisfy it for every input, as
before. This changes only `interp/`.

## Follow-up: [39] `element`, and a generic depth library

[39] `element` and [43] `content` are the second recursive pair, written the same way in
`formats/xml/spec/src/element.rs`: `element_with(e)` and `content_with(e)` are [39] and [43] with the
inner `element` as a parameter, `element_at(d)` the elements nested at most `d` deep, and
`p_element` their union. Every inner element follows the `<` of a start-tag, so `<` plays the
part that `(` plays for content particles.

Rather than repeat the content-particle proofs for `<`, they are now generic, in
`core/src/interp/depth.rs`: for any production `f` and marker character `c` such that `f`
*nests* in `c` (replacing the operand on strings with at most `n` markers changes `f` only on
strings with more than `n + 1`), `iter_at(f, d)` grows with `d`, a string with `p` markers is
in `iter_at(f, p + 1)`, and `fix(f) == f(fix(f))`. For [39], `lemma_element_nests` shows
that [39] nests in `<`, and `lemma_element_fixpoint` follows. The content-particle proofs are
unchanged; they could move to the generic library later.

The element checker is a depth table like the content-particle one, up to
`count_of('<', s) + 1`. The tags and the non-element parts of [43] are computed once per
input (`table_of`) and looked up at each depth.

[1] `document` (`formats/xml/spec/src/document.rs`) comes with it: `prolog element Misc*`, with both
tables as operands. It lets the differential check compare whole documents.

- 542 verification conditions in total; the element module has 51 and the depth library 21,
  and both verified on their first full attempt.
- 5 mutations caught: counting `>` instead of `<` for the bound, a table one depth too
  shallow, content pieces with `+` for `*`, start-tag and end-tag swapped, and `</` written
  as `<`.
- `formats/xml/oracle/spike/content_diff.py` compares 46,535 documents with libxml2 and expat: every
  token string of up to four tokens, 2,000 random elements up to depth 4 with one character
  deleted or duplicated, and hand-written tag and attribute variants. 740 documents that the
  grammar accepts but that break a constraint not yet specified for content (Element Type
  Match, Unique Att Spec, Entity Declared, Legal Character) are set aside by a plain
  unverified check. **0 disagreements** on the rest.

## Follow-up: checker performance

Review of [39] found three costs in the reference checkers (PR #13). Two are addressed
here; the third, dense ends vectors (quadratic memory), is deferred until Phase 2 shows the
oracle needs large inputs.

- **Early stop.** The element table stops as soon as a depth's table equals the previous one.
  This is sound because [39] is *local*: it decides each part of the input from its
  operand's verdicts on parts of the input (`lemma_element_local`, built from the generic
  `inside` lemmas in `interp/depth.rs`). So once two depths agree on every part, every
  deeper depth does (`lemma_iter_stable`). A root with 2,500 empty children now takes 4
  seconds instead of 2,500 depth passes.
- **Linear leaves.** `CharData` is closed under prefixes, so its ends come from one forward
  scan (`interp/chardata.rs`). The same holds for `[c]*` and `[c]+` (`ends_star_class`,
  `ends_plus_class`), now used for `Name` and `S`. A whole-string checker for a language
  whose strings all start with one character is tried only where the input has it
  (`ends_whole_from`; Reference, PEReference, PI, Comment, CDSect). The trailing
  `('?' | '*' | '+')?` of [48] is computed from the preceding ends in one pass
  (`ends_cat_opt_class`), which removed the cubic cost of the content-particle table over a
  whole document. A 10,000-character text node now takes 4.5 seconds (it did not finish in
  10 minutes before).

The contracts of every checker are unchanged. 570 verification conditions in total; 5
mutations caught (the `CharData` scan ignoring `]]>`, the star scan missing the empty
match, stopping without comparing tables, the Reference guard on `<`, the optional class
dropping the bare match). All five differential checks give the same results as before.

## Follow-up: WFC Element Type Match

Element Type Match ties the end-tag's `Name` to the start-tag's, and applies to every element
inside the content too. It is written by nesting depth like [39] (`formats/xml/spec/src/element.rs`):
`element_match_with(e)` is `EmptyElemTag | STag content ETag` with one `Name` shared by
`stag_named(n)` and `etag_named(n)` (an `exists` over `n`), `element_match_at(d)` the depths
and `wfc_element_type_match` their union. `spec_element_result` checks [39] first, then the
constraint, so each rejection names `P-39-ELEMENT` or `WFC-ELEMENT-TYPE-MATCH`.

The same generic library gives the fixpoint (`lemma_element_match_fixpoint`) and the early
stop (`lemma_element_match_local`). The checker needs one more fact: the start-tag's `Name`
is the longest run of `NameChar`s after `<`, because the next character is whitespace or `>`
(`lemma_matched_name`). So in each depth pass, the checker reads that run once per start
position and matches the end-tag against it; the run is not stored between passes.

- 590 verification conditions in total. 3 mutations caught: the `NameChar` run stopping one
  short, the constraint's rejection reported as `P-39-ELEMENT`, and the matched branch taken
  when the run is not a `Name`.
- `formats/xml/oracle/spike/content_diff.py` now decides Element Type Match with the verified checker
  (`interp::document::is_document_type_match`) instead of the plain check. 2,885 of the
  3,408 documents the grammar accepts also satisfy it; 217 that break a constraint still
  not specified (Unique Att Spec, Entity Declared, Legal Character in content) are set
  aside, down from 740. **0 disagreements** with libxml2 and expat on the rest.

## Follow-up: WFC Unique Att Spec

Unique Att Spec restricts the tags of [39], not the way they nest. `attributes_unique` is the
attribute list of [40] and [44], `(S Attribute)*`, minus `attributes_repeating`: the lists
`(S Attribute)* S n Eq AttValue (S Attribute)* S n Eq AttValue (S Attribute)*` for some `Name`
`n`. `stag_unique` and `empty_elem_tag_unique` are [40] and [44] with that list, and
`element_unique_with`, `element_unique_at` and `wfc_unique_att_spec` follow the pattern
above, so every tag in the element, to any depth, has unique attribute names.
`spec_unique_att_spec_result` names `P-39-ELEMENT` or `WFC-UNIQUE-ATT-SPEC`.

`spec_element_result` (Element Type Match) is left as it is. Each constraint has its own
verdict, as for the constraints of §2.8 and §4.1. A verdict that applies every constraint
belongs with [1] `document`, once the entity constraints are specified.

The depth table is now generic in the two tag languages (`tags_fn`, `tags_table` in
`interp/element.rs`): nesting and locality hold for any start-tag language that contains a
`<`. The new checker uses it; the [39] and Element Type Match tables are unchanged (the
[39] table moved onto it later; see the next follow-up).

The attribute-list checker cannot decide `exists n` with the matcher alone. It relies on one
fact, `lemma_repeat_witness`: a repeated `Name` starts right after whitespace and is the
whole run of `NameChar`s there, because `Eq` starts with whitespace or `=`. So the checker
takes each such run in the attribute list as a candidate `n` and decides the repeating lists
for it with the matcher. That scan works on the attribute list alone (up to its longest
match), so its cost depends on the length of the tag. Finding the list's ends and combining
the verdicts still uses vectors as long as the document, like every other leaf of the
matcher.

- 622 verification conditions in total. 3 mutations caught: the candidate scan ignoring a
  newline before a name, the attribute list cut to its shortest match, and the constraint's
  rejection reported as `P-39-ELEMENT`.
- `formats/xml/oracle/spike/content_diff.py` decides Unique Att Spec with the verified checker
  (`interp::document::is_document_unique_att_spec`). 2,876 of the 3,408 documents the
  grammar accepts satisfy both constraints; 208 that break Entity Declared or Legal Character
  in content are set aside, down from 217. **0 disagreements** with libxml2 and expat.

## Follow-up: one depth table for [39]

The [39] table (`element_table`) is now the generic `tags_table` with the tags of [40] and
[44], as CodeRabbit suggested on PR #17. `element_fn` is `tags_fn(p_stag(),
p_empty_elem_tag())`, so `lemma_element_nests` and `lemma_element_local` follow from the
generic `lemma_tags_nests` and `lemma_tags_local`. The duplicate step function, stability
lemma and table loop are gone (327 lines). The Element Type Match table stays separate: it
ties the end-tag's `Name` to the start-tag's, which `tags_fn` cannot express.

Only `formats/xml/spec/src/interp/` changes; every checker contract is the same.

- 616 verification conditions in total. 2 mutations caught: `element_fn` with the start-tag
  language for its empty-element tags, and `element_table` without the proof that start-tags
  contain `<`.
- `formats/xml/oracle/spike/element_diff.py` and `formats/xml/oracle/spike/content_diff.py` give the same results as
  before (0 disagreements), and checking a 10,000-character text or 2,500 children takes as
  long as before.

## Alternatives considered

| Option | Why not |
|---|---|
| Recursion on string length (`cp(s)` defined from `cp` on shorter strings) | Needs a length guard that is not in the W3C text; the reviewer has to convince themselves that it changes nothing |
| An inductive datatype of content-model trees, plus a printer | Reverses the direction of the spec (trees to strings), and the printer is a second grammar to review |
| A grammar interpreter over a deep embedding of the productions | The productions would become data, not spec functions a reviewer reads as the W3C text |

## Evidence

- [45] `elementdecl`, [46] `contentspec`, [47] `children`, [48] `cp`, [49] `choice`, [50]
  `seq` and [51] `Mixed` are in `formats/xml/spec/src/element_decl.rs`.
- 415 verification conditions in total, no `assume`, `admit` or `external_body`. The
  element-declaration module alone has 77, including the fixpoint and bound lemmas.
- 5 mutations caught: counting `)` instead of `(` for the bound, building the table one
  level too shallow, `seq` with `+` instead of `*`, `choice` separated by `,`, and `Mixed`
  closing with `)` instead of `)*`.
- `formats/xml/oracle/spike/element_diff.py` compares 69,272 declarations with libxml2 and expat:
  every string of up to five content-model tokens, 1,500 random valid models up to depth 4
  with one token deleted or duplicated, and hand-written `Mixed`, `EMPTY` and `ANY`
  variants. **0 disagreements.**

## Follow-up: content-particle tables by windows

Mutation fuzzing (plan §5.2) found W3C documents the checker took minutes on: `ibm54v01.xml`,
1,857 bytes, took 388 s. The content-particle table was built over the whole input, to depth
`lparens(s) + 1`, by each of the many checkers that match element declarations, so an
internal subset of `n` declarations cost about `n` depths over the square of the input.

- **Windows.** No content particle contains `>` (`lemma_cp_avoids_gt`, from the generic
  `avoids` lemmas in `interp/grammar.rs`), so no match from a position runs past the next
  `>`. `cp_table_full` builds the table of each window between `>`s at that window's own depth
  (`cp_table_whole`) and copies its rows into place (`embed_row`). The namespace table
  `cp_table_full_n` does the same (`lemma_cp_n_avoids_gt`). The matcher then runs over each window
  alone, at a depth of one more than the window's own `(`s: its cost (at worst cubic per depth,
  since a concatenation can merge a row for every end of its first part) is in the window's
  length, not the input's. The table keeps a full row per position, so filling it in is still
  quadratic in the input, in time and memory, but sets each entry once.
- **Bulk vectors.** `no_ends` and the copies of ends vectors are built with `vec![false; n]`
  and `slice_to_vec`, not one push at a time.

The contracts of every checker are unchanged; the proofs are mutation-checked (a row copied as
all `false`, windows split at `,`, and `QName` or `cp_at(d)` claimed to avoid a character
they contain are rejected). Of the 39 W3C documents that took over a second, 30 now take under
2 seconds (most under half a second). The other nine take 2 to 184 seconds, the 7,755-byte
`ibm05v04.xml` (errata-4e) the longest. Their remaining cost is the attribute-list declarations, matched
over the whole DTD for each element tag (`attrs::tag_attributes_of`, `params::roots_text_x`).
A later change reads the DTD once per document for those lookups (`att_type_of_roots`,
`att_default_of_roots`, the tree's `NormCtx`) and matches `PrefixedName` in one pass, splitting
only at the first `:` (`ends_cat_sep`): the 11 seeds over a second take 1 to 24 seconds, and
`ibm05v04.xml` 24.

## Verus findings

- **Loops forget closure contracts** too: a closure's `requires` and `ensures` known where
  it is created are unknown inside a later loop. Assert the fact needed (here
  `ends_fn_at(&look, s, ...)`) before the loop and put it in the invariant.
- A recursive `spec fn` can return a closure (`cp_at(d)` returns `cp_with(cp_at(d - 1))`)
  as long as the recursive call is outside the closure body.
- Ghost values captured by an executable closure must be `Ghost<_>` locals, read with
  `@` (`ga@`): mentioning a ghost parameter directly makes the closure `FnOnce`.
