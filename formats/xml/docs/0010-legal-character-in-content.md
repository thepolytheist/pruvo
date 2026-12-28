# 0010: WFC Legal Character on the character references read as references

- **Status:** Accepted (#58); implemented (#59, #60 and PR 4, follow-up below)
- **Date:** 2026-12-03
- **Plan step:** Phase 1, step 4 (plan §4); the part of WFC Legal Character that ledgers 0010,
  0011 and 0021 leave open

## Context

WFC Legal Character (XML 1.0 (Fifth Edition) §4.1) is attached to production [66] `CharRef`:
"Characters referred to using character references MUST match the production for Char." The
spec checks it in three places:

- `references::spec_char_ref_result`: one `CharRef` on its own;
- `expansion::entities_legal_characters`: every entity value (ledgers 0010, 0011) and every
  default value (ledger 0021) of the internal subset, as written and as read.

It does not check it for the character references that a document's content or attribute
values hold, either written in the document element or in a replacement text read in place of
an entity reference (§4.4.2, Included; §4.4.5, Included in Literal). The grammar of [43]
`content` and [10] `AttValue` takes any [67] `Reference`. So the spec accepts `<d>&#0;</d>`, and
`content_diff.py` sets such documents aside by a regex check (`wfc_filter`). Ledger 0011 notes
the replacement-text case as "still set aside".

## What the reference parsers do (libxml2 2.15.4, expat 2.11.0)

Probed in the pinned images. "Reject" means a non-zero exit status (ledgers 0001, 0002).

| Document | Pruvo today | libxml2 | expat |
|---|---|---|---|
| `<d>&#0;</d>`, `<d a='&#0;'/>`, `<d><e>&#xD800;</e></d>`, `<d>&#x110000;</d>` | accept | reject | reject |
| `<d><![CDATA[&#0;]]></d>`, `<d><!-- &#0; --></d>`, `<d><?p &#0;?></d>` | accept | accept | accept |
| `<!ENTITY e '&#38;#0;'>` (replacement text `&#0;`), `<d>&e;</d>` or `<d a='&e;'/>` | accept | reject | reject |
| the same, `e` never referenced | accept | accept | accept |
| `<!ENTITY f '&#38;#0;'><!ENTITY e '&f;'>`, `<d>&e;</d>` (indirect) | accept | reject | reject |
| `<!ENTITY e '<b a="&#38;#0;"/>'>`, `<d>&e;</d>` (in markup of the text) | accept | reject | reject |
| `<!ENTITY e '<![CDATA[&#38;#0;]]>'>` or a comment, `<d>&e;</d>` | accept | accept | accept |
| `<!ENTITY e '&#38;#0;'><!ATTLIST d a CDATA '&e;'>` (from a default value) | accept | reject | reject |

Both parsers check every character reference they read as a reference: in the document
element, and in each replacement text they read, in its context. A `&#0;` in a CDATA section,
a comment or a PI is not a reference, and an entity that is never referenced is never read.

## Decision (proposed)

**1. The character references of a string, as read.** New traced grammars, like
`element_refs` and `rt_refs` (decision 0006), but emitting the [66] `CharRef`s instead of the
entity references:

- `element_char_refs()`: the `CharRef`s of an [39] `element`, in content and in attribute
  values. They are the leaves the traced element grammar reads as `CharRef`, so a `CharRef` in a
  CDATA section, comment or PI is not one.
- `rt_char_refs(in_att, r, cs)`: those of a replacement text `r` read in an attribute value
  (`att_text_t`) or in content (`content_t`).

**2. The constraint.** `entities_legal_characters` gains two conjuncts, with the same rule
(`WFC-LEGAL-CHARACTER`) and the same place in `spec_expansion_result` (after No Recursion):

- every `CharRef` of the document element is legal (`wfc_legal_character`);
- for every reference `(a, n)` in `reachable(s, x, a, n)`, every `CharRef` of a replacement text
  of `n` in `x`, read in context `a`, is legal.

`reachable` covers the document element and, since ledger 0021, the default values, each
binding where it is read. An entity that is never reached is not checked, as both parsers do.
A replacement text that is not `content` (or `AttValue` text) has no trace, so this conjunct
holds of it, and P-43-CONTENT (or P-10-ATTVALUE) rejects it after.

**3. The checker.** The reference scanner of `interp::refscan` already reads each `CharRef`'s
name to its `;` and then drops it. It gains a flag: with it, the scanner also emits each
`CharRef`. Its proofs, production by production (`tcons`, `lcons`), are restated for both
values of the flag. With the flag off, they are the current ones. Then:

- `element_char_refs_of` and `rt_char_refs_of` are the executable forms;
- constraint 1 of `interp::entities` (Legal Character) also checks each reached node's
  replacement text (`node_ok`), and each split's document element.

**4. T4a.** The statement does not change. Legal Character is not among the conjuncts of part
2. `p_doc_ok` includes it, and only gets stronger.

**Rule IDs.** No new ones.

## Alternatives considered

- **A grammar with legal references.** Give [43] `content`, [39] `element` and [10] `AttValue`
  the reference rule as a parameter, as `int_subset_gen_a` does for the internal subset, and
  check `content` with `reference_legal`. The matcher of `interp::element` would need the
  parameter through every depth of the recursive element grammar. That is a larger change
  than a flag on the scanner, which already reads each `CharRef`.
- **Through the expansion.** Require every character of `doc_expansion` to be a `Char`. This is
  neat, but `char_of_ref` maps a reference's value to `u32`, which wraps for values past
  `u32::MAX`. It also leaves out default values, which `doc_expansion` does not expand, and the
  checker never computes the expansion.

## The PRs

1. This record, for review.
2. New items: `element_char_refs` and `rt_char_refs`, the scanner's flag, and their checkers
   and proofs.
3. A spec change with its ledger entry: `entities_legal_characters` with the two conjuncts. The
   checkers (`node_ok` for constraint 1, the element per split) and their proofs follow.
4. Tests and a harness run. `content_diff.py` drops its `wfc_filter` set-aside and compares
   these documents. The traceability row for Legal Character gets filled in.

## Follow-up: the harness (PR 4)

`formats/xml/oracle/spike/content_diff.py` no longer sets aside the documents whose document element holds
an illegal `CharRef` (`wfc_filter` is gone): Legal Character is specified and checked for every
character reference read as a reference (#60, ledger 0025). The script adds 46 documents:

- `CharRef`s written in the document element: `&#0;` in content and in an attribute value, a
  surrogate, `&#x110000;`, `&#xFFFE;`, a value past `u32::MAX`, legal ones, and `&#0;` in a CDATA
  section, a comment and a PI;
- entities whose replacement text holds an illegal `CharRef`, referenced in content, in an
  attribute value, nested, inside markup of the text, inside a CDATA section or a comment of the
  text, and from a default value of a used and an unused element type.

The random elements' deletions and duplications are now compared too. 46,959 documents, 2
disagreements, both the expat behaviour of ledger 0008 (`%p;` before the declaration), which
`content_diff.py` reported before this decision. Every document with a character reference gets
the same verdict from Pruvo, libxml2 and expat.

