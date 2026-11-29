# 0003: How productions are written

- **Status:** Accepted on merge
- **Date:** 2026-11-28
- **Plan step:** Phase 1, step 2 (plan §4)

## Context

Step 2 encodes about 90 numbered productions from XML 1.0 and Namespaces. Until now each
production was hand-translated into a predicate (`p_name`, `p_version_num`, ...). That works
for character ranges, but most productions are regular expressions with concatenation,
repetition and the grammar's `-` (exclusion) operator, for example
[15] `Comment ::= '<!--' ((Char - '-') | ('-' (Char - '-')))* '-->'`. A hand translation
("every `-` is followed by a non-`-`, and the body does not end in `-`") is a rewriting the
reviewer has to check, not a transcription. The plan asks for a mapping that is mechanical.

## Decision

**Productions are written with a small library of grammar combinators** in
`spec/src/grammar.rs` that mirror the notation of XML 1.0 §6 one-for-one: `lit`, `class`,
`cat`, `alt`, `minus`, `opt`, `star`, `plus`, and `str("...")` for string literals. A
production is a `Lang`, a predicate on code-point sequences, and reads almost symbol for
symbol like the W3C text:

```rust
/// `Comment ::= '<!--' ((Char - '-') | ('-' (Char - '-')))* '-->'`
pub open spec fn p_comment() -> Lang {
    cat(lit(str("<!--")), cat(star(comment_piece()), lit(str("-->"))))
}
```

The combinators themselves are part of the trusted spec. Each is one or two lines and is
checked against §6 directly. One subtlety is recorded on `class`: §6 says `[a-z]` and
`[^a-z]` match "any **Char**" in or outside the range, so every bracket class requires
`p_char`. `[^<&]` is "a `Char` other than `<` and `&`", not "any code point".

**Checkers stay as before**: each production has an executable checker proven equal to it
(`ensures r == p_x()(s@)`). The proofs go through a set of generic lemmas in
`spec/src/interp/grammar.rs` that turn combinator shapes into plain statements:

| Lemma | Turns | into |
|---|---|---|
| `lemma_star_class`, `lemma_plus_class` | `[c]*`, `[c]+` | every character satisfies `c` (and non-empty) |
| `lemma_cat_lit_left`, `lemma_cat_lit_right`, `lemma_cat_class_left` | a literal or class at either end of `A B` | a fixed split |
| `lemma_delimited` | `'open' inner 'close'` | prefix, suffix, middle in `inner` |
| `lemma_quoted` | `q [c]* q` | first and last are `q`, middle all `c` |
| `lemma_contains`, `lemma_star_without` | `[c]* t [c]*`, `[c]* - ([c]* t [c]*)` | contains / does not contain `t` |
| `lemma_minus_class_lit` | `[c] - 'x'` | the class `c` without `x` |

Production-specific lemmas are only needed where the grammar is genuinely irregular, so far
only the comment body (`lemma_comment_body`).

**Existing hand-written productions are not changed.** `Name` [5], `VersionNum` [26] and
`EncName` [81] get combinator transcriptions (`p_name_grammar`, `p_version_num_grammar`,
`p_enc_name_grammar`) proven equal to the hand-written definitions. A reviewer can check the
transcription against the W3C text instead of the hand translation, and no existing
definition changes.

## Productions added in this step

[3] `S`, [7] `Nmtoken`, [11] `SystemLiteral`, [12] `PubidLiteral`, [13] `PubidChar`,
[14] `CharData`, [15] `Comment`, [18] `CDSect`, [19] `CDStart`, [20] `CData`, [21] `CDEnd`.

Deferred, with the reason:

| Production | Reason |
|---|---|
| [6] `Names`, [8] `Nmtokens` | Referenced only by validity constraints (attribute types); add with the attribute-list declarations |
| [9] `EntityValue`, [10] `AttValue` | Added after §4.1; see below |
| [16] `PI`, [17] `PITarget` | Added in the next PR; see below |

## Follow-up: [16] `PI` and [17] `PITarget`

Added after this decision was accepted, in the same style (`spec/src/pi.rs`). `PITarget`
excludes exactly the three-letter `xml` in any case; longer names starting with `xml` are
valid. The checker finds the end of the target at the first whitespace character; one
lemma (`lemma_pi_middle`) proves that every reading of the PI agrees on that split, and
another (`lemma_s_then_content`) that the leading `S` can always be split after its first
character. 90 verification conditions in total; 5 mutations caught; `oracle/spike/pi_diff.py`
compares 35,217 PIs with libxml2 and expat with 0 disagreements once libxml2 warnings are
no longer counted as rejections ([ledger 0002](../../ledger/0002.md)).

## Follow-up: §4.1 references

[66] `CharRef`, [67] `Reference`, [68] `EntityRef` and [69] `PEReference` are in
`spec/src/references.rs`, with the second well-formedness constraint to get a rule ID:
**WFC Legal Character** (`WFC-LEGAL-CHARACTER`), with `P-66-CHARREF` for a string that is
not a `CharRef` at all. The value of a reference is specified as an unbounded integer
(`decimal_value`, `hex_value`); the checker computes it saturating at 0x110000 and is proven
to agree, so arbitrarily long digit strings cannot overflow or wrap. 115 verification
conditions in total; 5 mutations caught (one further mutant, loosening the legality bound,
is equivalent because `is_char` already rejects 0x110000);
`oracle/spike/charref_diff.py` compares 26,181 references with libxml2 and expat with 0
disagreements, including 32- and 64-bit overflow values. The other constraints on entity
references (Entity Declared, Parsed Entity, No Recursion, In DTD) need entity declarations
and are left to the entity layer (plan §4 step 4).

## Follow-up: [9] `EntityValue` and [10] `AttValue`

Both are a quote, a run of pieces (an ordinary character or a reference) and the same quote.
A reference starts with `&` (or `%` in an entity value), which no ordinary character can
be, and ends at its first `;` (`lemma_reference_shape`, `lemma_pe_reference_shape`). So a
run splits into pieces in exactly one way: `lemma_value_token` proves one step of that
split for all four combinations of production and quote, and the checker scans left to
right. 126 verification conditions in total; 5 mutations caught;
`oracle/spike/value_diff.py` compares 90,484 values with libxml2 and expat with 0
disagreements. The constraints on attribute values ([41] `Attribute`: No External Entity
References, No `<` in Attribute Values) belong to [41] and come with it.

## Follow-up: the XML declaration (§2.8)

[23] `XMLDecl`, [24] `VersionInfo`, [25] `Eq`, [27] `Misc`, [32] `SDDecl` and [80]
`EncodingDecl` are in `spec/src/prolog.rs` and `spec/src/encoding.rs`. The checker
(`spec/src/interp/xml_decl.rs`) rests on layout lemmas in `interp/prolog_layout.rs`: `S`
and `S?` end at the first non-whitespace character; every `name = "value"` part has
exactly two quotes and ends at the second (`lemma_kv_shape`, `lemma_quote_shape_unique`);
and whether an optional part is present is decided by the next non-whitespace character
(`lemma_opt_by_first`). A generic `lemma_cat_assoc` regroups `Eq` and the value. 173
verification conditions in total; 5 mutations caught. `oracle/spike/xml_decl_diff.py`
compares 19,002 declarations with libxml2 and expat; all 48 disagreements are one libxml2
bug, accepting `version='1.'` ([ledger 0003](../../ledger/0003.md)). [22] `prolog` and
[28]–[29] wait for the markup declarations; [30]–[31] are out of scope.

## Evidence

- 79 verification conditions, no `assume`, `admit` or `external_body`. The generic lemmas
  all verified on their first or second attempt.
- 19 unit tests.
- Mutation check: seven injected bugs are each rejected by Verus (a comment accepting a
  trailing `-`, `CharData` accepting `&`, the substring search missing a match at position
  0, `SystemLiteral` allowing the quote inside, `PubidChar` dropping `%`, the `CDSect` middle
  off by one, `S` accepting U+00A0).
- Differential check (`oracle/spike/syntax_diff.py`): every body over `-`, `a`, `>`, `]` up
  to length 7, as `<r><!--body--></r>` and `<r><![CDATA[body]]></r>`, through the verified
  checkers, libxml2 2.15.4 and expat 2.11.0: 42,110 documents, **0 disagreements**. Comment
  bodies containing `-->` (1,580) are skipped, because the comment then ends early and the
  document can be well-formed for an unrelated reason.

## Verus findings

- **String literals work in spec code**: `"<!--"@` is a `Seq<char>`, and `reveal_strlit`
  exposes its contents to the solver. Every proof that uses a literal's length or characters
  needs the reveal, including inside loops.
- **Closures over characters are extensionally equal automatically**; languages (`Lang`)
  need a pointwise `assert forall` first, then `=~=`.
- **Loops forget everything not in the invariant, even immutable ghost bindings.** A
  `let ghost c = ...` made before a loop is unknown inside it. Use the defining expression
  directly, or put the fact in the invariant.
- **Verus checks arithmetic overflow on every increment**, including `k += 1` in a search
  loop whose bound is `s.len() - t.len()`. Structure loops so the counter never passes the
  last valid value.
- Running many full verifications back to back in one process can exhaust the container's
  memory. Run mutation checks one at a time.
