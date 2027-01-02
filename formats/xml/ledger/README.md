# Validation ledger

Every disagreement between the spec, the W3C XML Conformance Test Suite and the reference
parsers (libxml2, expat, Xerces-C) is recorded here with exactly one classification
(plan §5.3). Majority vote is not the rule; the W3C text is.

| Class | Meaning | Action |
|---|---|---|
| `SPEC-BUG` | Our spec is wrong | Fix the spec in its own PR, add a regression test |
| `IMPL-BUG:<lib>` | A reference library is wrong per the W3C text | Report upstream (coordinated disclosure if security-relevant) |
| `STD-AMBIGUITY` | The W3C text supports more than one reading | Document both, choose one, cite errata or WG discussion |
| `SUITE-BUG` | The test suite's expectation is wrong | Document with justification |
| `CONFIG` | A library option or default, not semantics | Normalize the harness configuration |
| `OUT-OF-SCOPE` | Involves an excluded feature | Record and defer |
| `SUPERSEDED` | A spec item is replaced by a fuller one (not a disagreement) | Remove it in its own PR, keeping or retiring its rule IDs explicitly |

Entries are `formats/xml/ledger/NNNN.md`, numbered in order, starting from [TEMPLATE.md](TEMPLATE.md).
`scripts/ledger_page.py` makes [one page](https://thepolytheist.github.io/pruvo/ledger/) of every format's entries,
and fails if the table below and an entry disagree about its class.

| Entry | Summary | Class |
|---|---|---|
| [0001](0001.md) | `:` in a Name: accepted by the spec, rejected by namespace-aware libxml2 | CONFIG |
| [0002](0002.md) | PI targets starting with `xml`: a libxml2 warning, not a rejection | CONFIG |
| [0003](0003.md) | libxml2 accepts the version number `1.` | IMPL-BUG:libxml2 |
| [0004](0004.md) | `:` in entity and notation names: accepted by the spec, rejected by namespace-aware libxml2 | CONFIG |
| [0005](0005.md) | libxml2 accepts `NDATA` without a notation name before `>` | IMPL-BUG:libxml2 |
| [0006](0006.md) | libxml2 allows an undeclared parameter-entity reference inside a markup declaration in the internal subset | IMPL-BUG:libxml2 |
| [0007](0007.md) | The bare-element spike is superseded by productions [39]–[44] | SUPERSEDED |
| [0008](0008.md) | expat ignores a declaration after an internal parameter-entity reference (its default; `-p` agrees with the spec) | CONFIG |
| [0009](0009.md) | `ge_decl_def` accepts any language as the `EntityDef` of a declaration (latent) | SPEC-BUG |
| [0010](0010.md) | The replacement text of a character reference to an illegal character is unspecified | SPEC-BUG |
| [0011](0011.md) | Legal Character is checked only in the entity values of referenced entities; libxml2 and expat check every declaration | SPEC-BUG |
| [0012](0012.md) | `measures_of` cannot be established for any non-empty list of references (its only trigger is its own recursive call) | SPEC-BUG |
| [0013](0013.md) | `spec_expansion_result` accepts a document whose replacement text references an undeclared, unparsed or (in an attribute value) external entity | SPEC-BUG |
| [0014](0014.md) | The binding declaration of a parameter entity is not pinned to a position (`pe_binds` depended on a parse) | SPEC-BUG |
| [0015](0015.md) | Entities bind and expand over the internal subset, not over the DTD as read (decision 0007, PR 3a) | SPEC-BUG |
| [0016](0016.md) | Parameter-entity inclusions escape the expansion budget, and the checker reads the DTD without a bound (decision 0008) | SPEC-BUG |
| [0017](0017.md) | libxml2 processes entity declarations after an unread parameter-entity reference (§5.1) | IMPL-BUG:libxml2 |
| [0018](0018.md) | libxml2 accepts, with `standalone='yes'`, a reference to an entity declared only inside a parameter entity | IMPL-BUG:libxml2 |
| [0019](0019.md) | A parameter-entity reference inside an entity value in an internal parameter entity's replacement text: the spec rejects, libxml2 and expat accept | STD-AMBIGUITY |
| [0020](0020.md) | With `standalone='yes'`, a binding declaration from a parameter entity and another outside it: the spec and libxml2 accept, expat rejects | STD-AMBIGUITY |
| [0021](0021.md) | Entity references in attribute-list default values escape the reference constraints: the spec accepted what both reference parsers reject | SPEC-BUG |
| [0022](0022.md) | The expansion budget does not count the expansions of attribute-list default values: a billion laughs in an unused default value was within budget | SPEC-BUG |
| [0023](0023.md) | expat does not check the well-formedness of declarations after an unread parameter-entity reference: `&#0;`, `<` or a bare `&` in a default value there | IMPL-BUG:expat |
| [0024](0024.md) | With `standalone='yes'`, an undeclared reference in a default value read from a parameter entity: the spec and expat accept, libxml2 rejects | STD-AMBIGUITY |
| [0025](0025.md) | WFC Legal Character is not checked on the character references read as references (decision 0010) | SPEC-BUG |
| [0026](0026.md) | The encoding declaration is not checked against the encoding of the bytes (§4.3.3; W3C suite `rmt-e2e-61`, `hst-lhs-007`, `hst-lhs-008`); fixed by decision 0014 | SPEC-BUG |
| [0027](0027.md) | Namespaces in XML 1.0 is not specified, so the spec accepts the 23 namespace not-wf tests of the W3C suite (resolved: decision 0011, `document_result`) | SPEC-BUG |
| [0028](0028.md) | `tag_default_measure` cannot be used: its inner quantifier's only trigger is inside a nested `exists` | SPEC-BUG |
| [0029](0029.md) | The verdict reads the document before line-end normalization (§2.11); now every rule reads `le_norm(s)` | SPEC-BUG |
| [0030](0030.md) | The tree and attribute-value normalization relate an illegal character reference to an unspecified character (as ledger 0010) | SPEC-BUG |
| [0031](0031.md) | Names with a colon that XML 1.0 allows break the namespace rules: the spec rejects eight XML-catalog tests of the W3C suite | CONFIG |
| [0032](0032.md) | An undeclared entity that is only a validity error is not read: the spec rejects `rmt-e3e-13` as out of scope | OUT-OF-SCOPE |
| [0033](0033.md) | Clark's canonical form writes the internal subset's PIs; the model, after the Infoset, has none (`ibm-valid-P29-ibm29v01.xml`) | OUT-OF-SCOPE |
| [0034](0034.md) | A CR from `&#13;` in an entity's replacement text stays a CR; expat writes it as LF in PI data | IMPL-BUG:expat |
| [0035](0035.md) | A CR from `&#13;` in an entity's replacement text stays a CR; libxml2 writes it as LF, in text and PI data | IMPL-BUG:libxml2 |
| [0036](0036.md) | Xerces-C accepts an XML declaration whose `VersionNum` is malformed (`not-wf-sa-102`, `o-p26fail1`, `o-p26fail2`) | IMPL-BUG:xerces-c |
| [0037](0037.md) | Xerces-C misses two namespace constraints: `xmlns` as an element prefix, and namespace names equal only after normalization | IMPL-BUG:xerces-c |
| [0038](0038.md) | Xerces-C normalizes tokenized attribute values differently: enumerated values untrimmed, a tab from `&#9;` made a space | IMPL-BUG:xerces-c |
| [0039](0039.md) | libxml2 keeps a CR LF in an entity value as two line ends, so an attribute value gets two spaces (`valid-sa-108`) | IMPL-BUG:libxml2 |
| [0040](0040.md) | libxml2's tree drops a declaration of the `xml` prefix (`rmt-ns10-028`, `hst-bh-005`) | CONFIG |
| [0041](0041.md) | libxml2 reports a repeated ID value as an error without validating; the harness counts it as a rejection | CONFIG |
| [0042](0042.md) | Element Type Match is not checked in an entity's replacement text: `<c></d>` from an entity is accepted as `<c></c>` | SPEC-BUG |
| [0043](0043.md) | libxml2 reports a namespace name that is not a URI reference as an error | CONFIG |
| [0044](0044.md) | With entity substitution or attribute defaults on, libxml2 reports an undeclared parameter-entity reference as an error | CONFIG |
| [0045](0045.md) | libxml2 checks `xml:id` values, from a Recommendation outside v1's scope | CONFIG |
| [0046](0046.md) | Entity Declared before the first parameter-entity reference: expat and Xerces-C check defaults at their declaration, the spec applies §4.1 to the whole document | STD-AMBIGUITY |
| [0047](0047.md) | Legal Character in an entity declaration after an unread parameter entity: expat does not check it (as ledger 0023) | IMPL-BUG:expat |
| [0048](0048.md) | Xerces-C processes attribute-list declarations after an unread parameter-entity reference | IMPL-BUG:xerces-c |
| [0049](0049.md) | Xerces-C accepts a document whose encoding declaration contradicts its bytes | IMPL-BUG:xerces-c |
| [0050](0050.md) | libxml2 only warns when the encoding declaration contradicts a byte order mark | IMPL-BUG:libxml2 |
| [0051](0051.md) | expat accepts a UTF-8 byte order mark with another encoding declared | IMPL-BUG:expat |
| [0052](0052.md) | Xerces-C stops at a NUL byte after the document element and accepts the document | IMPL-BUG:xerces-c |
| [0053](0053.md) | libxml2 accepts UTF-16 without a byte order mark when the declaration names another encoding | IMPL-BUG:libxml2 |
| [0054](0054.md) | libxml2 reports a fragment identifier in a system identifier as an error; the harness counts it as a rejection | CONFIG |
| [0055](0055.md) | The spec rejects a declared `iso-8859-1` as out of scope; expat and Xerces-C read it | OUT-OF-SCOPE |
| [0056](0056.md) | libxml2 does not check the names in the DTD against `QName` | IMPL-BUG:libxml2 |
| [0057](0057.md) | Xerces-C checks the document type name against `QName` but not the names in declarations | IMPL-BUG:xerces-c |
| [0058](0058.md) | expat checks the colons of the names in the DTD, not that they are `QName`s | IMPL-BUG:expat |
| [0059](0059.md) | libxml2 checks the names of entities and notations it declares, not the names that refer to them | IMPL-BUG:libxml2 |
| [0060](0060.md) | Xerces-C checks the names of entities and notations it declares, not the names that refer to them | IMPL-BUG:xerces-c |
| [0061](0061.md) | An empty default value costs nothing in the tree's budget, so the budget does not bound the tree | SPEC-BUG |
| [0062](0062.md) | A default's name costs nothing in the tree's budget, so the budget does not bound the tree's names | SPEC-BUG |
| [0063](0063.md) | With `standalone='yes'`, an undeclared parameter-entity reference is rejected as WFC Entity Declared, which covers only general entities | SPEC-BUG |
| [0064](0064.md) | Xerces-C accepts, with `standalone='yes'`, a reference to an entity declared only inside a parameter entity | IMPL-BUG:xerces-c |
| [0065](0065.md) | With `standalone='yes'`, libxml2, expat and Xerces-C reject an undeclared parameter-entity reference, which is only a validity error | IMPL-BUG:libxml2, IMPL-BUG:expat, IMPL-BUG:xerces-c |
| [0066](0066.md) | A parameter-entity reference within a declaration of an included replacement text is reported as WFC PE Between Declarations instead of WFC PEs in Internal Subset | SPEC-BUG |
| [0067](0067.md) | A document v1 does not read, for an unread entity or its encoding, is reported as not well-formed | SPEC-BUG |
