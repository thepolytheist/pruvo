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
`core/src/grammar.rs` that mirror the notation of XML 1.0 §6 one-for-one: `lit`, `class`,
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
`core/src/interp/grammar.rs` that turn combinator shapes into plain statements:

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

Added after this decision was accepted, in the same style (`formats/xml/spec/src/pi.rs`). `PITarget`
excludes exactly the three-letter `xml` in any case; longer names starting with `xml` are
valid. The checker finds the end of the target at the first whitespace character; one
lemma (`lemma_pi_middle`) proves that every reading of the PI agrees on that split, and
another (`lemma_s_then_content`) that the leading `S` can always be split after its first
character. 90 verification conditions in total; 5 mutations caught; `formats/xml/oracle/spike/pi_diff.py`
compares 35,217 PIs with libxml2 and expat with 0 disagreements once libxml2 warnings are
no longer counted as rejections ([ledger 0002](../../formats/xml/ledger/0002.md)).

## Follow-up: §4.1 references

[66] `CharRef`, [67] `Reference`, [68] `EntityRef` and [69] `PEReference` are in
`formats/xml/spec/src/references.rs`, with the second well-formedness constraint to get a rule ID:
**WFC Legal Character** (`WFC-LEGAL-CHARACTER`), with `P-66-CHARREF` for a string that is
not a `CharRef` at all. The value of a reference is specified as an unbounded integer
(`decimal_value`, `hex_value`); the checker computes it saturating at 0x110000 and is proven
to agree, so arbitrarily long digit strings cannot overflow or wrap. 115 verification
conditions in total; 5 mutations caught (one further mutant, loosening the legality bound,
is equivalent because `is_char` already rejects 0x110000);
`formats/xml/oracle/spike/charref_diff.py` compares 26,181 references with libxml2 and expat with 0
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
`formats/xml/oracle/spike/value_diff.py` compares 90,484 values with libxml2 and expat with 0
disagreements. The constraints on attribute values ([41] `Attribute`: No External Entity
References, No `<` in Attribute Values) belong to [41] and come with it.

## Follow-up: the XML declaration (§2.8)

[23] `XMLDecl`, [24] `VersionInfo`, [25] `Eq`, [27] `Misc`, [32] `SDDecl` and [80]
`EncodingDecl` are in `formats/xml/spec/src/prolog.rs` and `formats/xml/spec/src/encoding.rs`. The checker
(`formats/xml/spec/src/interp/xml_decl.rs`) rests on layout lemmas in `interp/prolog_layout.rs`: `S`
and `S?` end at the first non-whitespace character; every `name = "value"` part has
exactly two quotes and ends at the second (`lemma_kv_shape`, `lemma_quote_shape_unique`);
and whether an optional part is present is decided by the next non-whitespace character
(`lemma_opt_by_first`). A generic `lemma_cat_assoc` regroups `Eq` and the value. 173
verification conditions in total; 5 mutations caught. `formats/xml/oracle/spike/xml_decl_diff.py`
compares 19,002 declarations with libxml2 and expat; all 48 disagreements are one libxml2
bug, accepting `version='1.'` ([ledger 0003](../../formats/xml/ledger/0003.md)). [22] `prolog` and
[28]–[29] wait for the markup declarations; [30]–[31] are out of scope.

## Follow-up: a generic matcher, and §4.2 and §4.7 declarations

The layout proofs for §2.8 took about 1,100 lines for six productions, almost all of it
showing that a string splits in only one way. That does not scale to the roughly 30
productions of the markup declarations. From here on, checkers are built with a **generic
matcher** (`core/src/interp/ends.rs`) instead.

For a start position `i`, an *ends function* computes every `j` such that `s[i..j]` is in
the language: a vector of `s.len() + 1` booleans (`is_ends`). Each combinator has one,
proven once, that takes the ends functions of its operands as arguments: `ends_lit`,
`ends_class`, `ends_cat` (and `ends_cat3` to `ends_cat9` for the right-nested chains
productions are written as), `ends_alt`, `ends_opt`, `ends_minus`, `ends_star`, `ends_plus`.
`ends_whole` lifts an existing whole-string checker, so every production already proven can
be used as an operand. `matches` turns an ends function into a checker with the usual
`ensures r == p_x()(s@)`.

A checker is then the production transcribed into calls, for example

```rust
// [75] ExternalID ::= 'SYSTEM' S SystemLiteral | 'PUBLIC' S PubidLiteral S SystemLiteral
ends_alt(s, k, &ends_external_id_system, &ends_external_id_public, Ghost(..), Ghost(..))
```

and Verus checks that each call's ghost language matches the operand's ends function and
that the result is the production's language. No split lemma is needed, ambiguity costs
nothing, and a mismatch between the transcription and the spec is a verification error.
The price is speed: `cat` and `star` are quadratic in the input length times their
operands' cost. That is acceptable for a reference interpreter; the parser is Phase 3.

Existing checkers are not changed.

[70] `EntityDecl`, [71] `GEDecl`, [72] `PEDecl`, [73] `EntityDef`, [74] `PEDef`, [75]
`ExternalID` and [76] `NDataDecl` (§4.2) and [82] `NotationDecl` and [83] `PublicID` (§4.7)
are in `formats/xml/spec/src/entity_decl.rs` and `formats/xml/spec/src/notation.rs`, with checkers in the
matching `interp/` modules. 241 verification conditions in total. Seven mutations are
caught: `star` without the empty match, `cat` skipping the split at the start, `lit`
ignoring its prefix check, `minus` not subtracting, `class` ignoring its predicate, `GEDecl`
requiring whitespace before `>`, and a wrong letter in `<!ENTITY`.
`formats/xml/oracle/spike/decl_diff.py` compares 21,600 declarations, each in an internal subset, with
libxml2 and expat. Of the 882 disagreements, 834 are colons in entity and notation names,
which namespace-aware libxml2 rejects ([ledger 0004](../../formats/xml/ledger/0004.md), CONFIG), and 48
are a libxml2 bug, accepting `NDATA` with no notation name before `>` ([ledger
0005](../../formats/xml/ledger/0005.md)). Two constraints on declarations in the internal subset are kept
out of the inputs, because they belong to [28b] `intSubset` and the entity layer: WFC PEs in
Internal Subset (no `%` in entity values) and WFC Legal Character in entity values.

## Follow-up: §3.3 attribute-list declarations

[52] `AttlistDecl`, [53] `AttDef`, [54] `AttType`, [55] `StringType`, [56] `TokenizedType`,
[57] `EnumeratedType`, [58] `NotationType`, [59] `Enumeration` and [60] `DefaultDecl` are in
`formats/xml/spec/src/attlist.rs`, with the two repeated parts of [58] and [59] named
(`notation_type_more`, `enumeration_more`). [6] `Names` and [8] `Nmtokens`, deferred above,
are added with them, in `names.rs` and `common.rs`; their `#x20` is the class `x20()`.
Every checker is built with the generic matcher, one ends function per sub-expression, so
the interp code repeats the spec's structure exactly. 337 verification conditions in total;
all the new ones verified on the first attempt. 5 mutations caught (`IDREFS`
misspelt, `#FIXED` without whitespace, `AttDef+` for `AttDef*`, a tab accepted as the
`Names` separator, the leading `S` of `AttDef` made optional).
`formats/xml/oracle/spike/attlist_diff.py` compares 4,978 declarations with libxml2 and expat: **0
disagreements**. Defaults contain no entity references, because the constraints on them
(Entity Declared, No `<` in Attribute Values, No External Entity References) belong to the
entity layer.

## Follow-up: §2.8 document type declaration and prolog

[22] `prolog`, [28] `doctypedecl`, [28a] `DeclSep`, [28b] `intSubset` and [29]
`markupdecl` are in `formats/xml/spec/src/prolog.rs` and `formats/xml/spec/src/dtd.rs`, which completes the
productions of §2.8 inside the v1 scope ([30] and [31], the external subset, are out of
scope). A markup declaration can be an element type declaration, so these checkers take the
content-particle table of [decision 0004](0004-recursive-productions.md) as an operand.

**WFC PEs in Internal Subset** is the second constraint with its own rule IDs
(`WFC-PES-IN-INTERNAL-SUBSET`, and `P-28B-INTSUBSET` for a string that is not an internal
subset at all). In the grammar a [69] `PEReference` can occur inside a markup declaration
only within a [9] `EntityValue`; elsewhere `%` is data. So the constraint is written as
[28b] with every entity value drawn from [9] without its `PEReference` alternative
(`entity_value_without_pe`). To write that without changing [70]–[74], the entity
declarations gain forms with the entity value as a parameter (`entity_decl_with(ev)` and
the rest), proven equal to the productions when `ev` is [9] (`lemma_entity_decl_with`).

466 verification conditions in total. 5 mutations caught: `%` allowed in a PE-free entity
value, `intSubset` with `+` for `*`, a constraint failure reported as well-formed, the
constraint checked with the full `EntityValue`, and the internal-subset brackets swapped.
`formats/xml/oracle/spike/dtd_diff.py` compares 32,157 prologs, each followed by `<r/>`, with libxml2
and expat. All 1,050 disagreements are one libxml2 bug: it enforces the constraint only for
a reference to a declared parameter entity ([ledger 0006](../../formats/xml/ledger/0006.md)). WFC PE
Between Declarations (the replacement text of a `DeclSep` reference) belongs to the entity
layer, so the inputs reference only undeclared entities or ones with valid replacement
text.

## Evidence

- 79 verification conditions, no `assume`, `admit` or `external_body`. The generic lemmas
  all verified on their first or second attempt.
- 19 unit tests.
- Mutation check: seven injected bugs are each rejected by Verus (a comment accepting a
  trailing `-`, `CharData` accepting `&`, the substring search missing a match at position
  0, `SystemLiteral` allowing the quote inside, `PubidChar` dropping `%`, the `CDSect` middle
  off by one, `S` accepting U+00A0).
- Differential check (`formats/xml/oracle/spike/syntax_diff.py`): every body over `-`, `a`, `>`, `]` up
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
