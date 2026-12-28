# 0011: Namespaces in XML 1.0

- **Status:** Proposed: the design is for review. The productions of point 1 and the four
  constraints of point 3 over a given raw tree are specified, with their checkers
  (`namespaces.rs`, `interp/namespaces.rs`). The name rules of point 2 are specified, with their
  checkers: the names in the tree and the PI targets outside the document element
  (`namespaces.rs`), and the names in the DTD, as written and as read, and of the references in
  the document element (`nsnames.rs`, `interp/nsnames.rs`). Each rule on a whole document, as
  `outcome::ns_qnames` and `ns_ncnames` state it, is checked by `interp::outcome::ns_names_x`.
  Their place in the document's verdict follows
- **Date:** 2026-12-04
- **Plan step:** Phase 1, steps 2 and 3 (plan §4): the productions and constraints of Namespaces
  in XML 1.0 (Third Edition), in scope for v1 (plan §2); ledger 0027

## Context

Namespaces in XML 1.0 (Third Edition, W3C Recommendation 8 December 2009; "NS" below) is in scope
for v1, but the spec has none of it yet. It has only the data model's slots for namespaces
(`model::Name`, `NamespaceBinding`, `Element::namespace_attributes` and `in_scope_namespaces`,
decision 0002). The W3C suite run (#62) accepts 23 namespace `not-wf` tests that it should
reject (ledger 0027). Ledgers 0001 and 0004 record colons in names that the spec accepts and
namespace-aware libxml2 rejects (CONFIG).

NS adds two kinds of rule on top of XML 1.0 well-formedness:

- **Names (NS §7).** A document is namespace-well-formed only if:
  - every element and attribute name matches [7] `QName`;
  - every other token that XML 1.0 requires, for well-formedness, to match `Name` matches [4]
    `NCName`. Tokens that must match `Name` only for validity, such as `ID` values, are left to
    namespace validity, which is out of scope.

  NS restates productions [12] to [21] of XML 1.0 with `QName`: the tags, `doctypedecl`,
  `elementdecl`, `cp`, `Mixed`, `AttlistDecl` and `AttDef`. In `AttDef`, `NSAttName` may also
  stand for the name.
- **Four namespace constraints (NSCs), about bindings and values:**
  - Reserved Prefixes and Namespace Names (§3, on [2]);
  - Prefix Declared (§5, on [12] to [15]);
  - No Prefix Undeclaring (§5, on [15]);
  - Attributes Unique (§6.3, on [15]).

  Each depends on which declarations are in scope at an element (§6.1, §6.2). Each also depends
  on the normalized value of a namespace declaration attribute (§2.3, which defers to XML 1.0
  §3.3.3).

A processor must report violations of namespace well-formedness. It need not check that
namespace names are URI references (NS §8).

## What the reference parsers do (libxml2 2.15.4, expat 2.11.0)

Probed in the pinned images: libxml2 runs `xmllint --noout --nonet`, which is namespace-aware by
default, and expat runs `xmlwf -n`, its namespace mode. libxml2 reports namespace errors on
standard error with exit status 0. Per ledgers 0001 and 0002, an error diagnostic counts as a
rejection.

**Where both agree with NS:**

| Document | libxml2 | expat |
|---|---|---|
| `<a:b/>`, `<a p:x="1"/>`, `<a><b xmlns:p="u"/><p:c/></a>` (unbound prefix) | reject | reject |
| `<a:b:c xmlns:a="u"/>`, `<a: …/>`, `<:a/>`, `<a xmlns:="u"/>` (not a QName) | reject | reject |
| `<?a:b?>`, `<!ENTITY a:b …>`, `<!ENTITY % a:b …>`, `<!NOTATION a:b …>`, `&a:b;` (a colon in an NCName token) | reject | reject |
| `<a xmlns:p=""/>`, or `&e;` with an empty `e`, or `<p:b xmlns:p=""/>` inside `xmlns:p="u"` | reject | reject |
| `xmlns:xml` bound to another name, another prefix (or the default) bound to the `xml` namespace, any `xmlns:xmlns`, a prefix bound to the `xmlns` namespace, `<xmlns:a/>` | reject | reject |
| `xmlns:p="u" xmlns:q="u" p:x="1" q:x="2"` (the same expanded name) | reject | reject |
| the same through `&#117;` or an entity reference in a declaration's value | reject | reject |
| `xmlns:p` and `xmlns:q` declared `NMTOKEN` in the internal subset, with the values `" u"` and `"u"` | reject | reject |
| a default `q:x` from an `ATTLIST`, clashing with a specified `p:x` bound to the same name | reject | reject |
| `<a xmlns=""/>`, `xmlns:xml` bound to its own name, `<a xml:lang="en"/>`, `xmlns:Xml`, `xmlns:xmlfoo`, `p:xmlns="1"` | accept | accept |
| `xmlns="u" xmlns:p="u" x="1" p:x="2"` (the default namespace does not apply to attributes) | accept | accept |
| `<!DOCTYPE p:a [<!ATTLIST p:a xmlns:p CDATA "u">]><p:a/>`, `<!ATTLIST a xmlns:p CDATA "u">` with `<a p:x="1"/>` (declared by a default) | accept | accept |
| `<!ENTITY e "<b xmlns:p='u'><p:c/></b>">` with `<a>&e;</a>` | accept | accept |

**Where they differ:**

| Document | libxml2 | expat | NS |
|---|---|---|---|
| `<!ENTITY e "<p:b/>">`, `<a xmlns:p="u">&e;</a>` | reject: "Namespace prefix p on b is not defined" | accept | accept: `p:b` is a child of `a`, in its scope (§6.1) |
| `<!ATTLIST a xmlns:p CDATA "">`, `<a/>` | accept | reject: "must not undeclare prefix" | reject: No Prefix Undeclaring applies to the attribute, specified or defaulted |
| `<!ATTLIST a xmlns:xml CDATA "u">`, `<a/>` | accept | reject | reject: Reserved Prefixes |
| `<!ELEMENT a:b:c EMPTY>`, `<!ATTLIST a x:y:z …>` | accept | reject | reject: [17] and [21] take a `QName` |
| `NOTATION (n\|m:k)` in an `AttType`, `NDATA m:k` | accept | reject | reject: XML 1.0 requires `Name` there ([58], [76]), so NS requires `NCName` |
| `<!ENTITY e "&p:x;">` or `"%p:x;"`, `e` never referenced | accept | reject | reject: the reference's name is a `Name` token of the internal subset ([9], [68], [69]) |
| `xmlns:p="u&#9;" xmlns:q="u " p:x="1" q:x="2"` | reject: "'u\t' is not a valid URI" | accept | accept: the normalized values `u` + tab and `u` + space differ (§3.3.3: a character reference adds its character, not a space), and NS §8 does not require URI checks |

Every libxml2 column that differs from NS is either a check NS does not require (URI syntax) or
a constraint libxml2 skips on defaulted attributes, DTD names or entity replacement texts. These
become ledger entries in PR 4.

## Decision (proposed)

**1. Namespace well-formedness is a layer over XML 1.0.** A new module, `formats/xml/spec/src/namespaces.rs`,
holds:

- the NS productions [1] to [4] and [7] to [11] as grammar combinators (decision 0003), named
  `ns_p_nc_name`, `ns_p_qname` and so on, with the `NS` prefix to keep them apart from XML 1.0's;
- the NS constraints, each as its own predicate.

The orphaned productions [5] and [6] (appendix F) are not encoded. The restated productions [12]
to [21] are not new grammars either. XML 1.0 already parses those documents, so each restated
production becomes a name constraint on the XML 1.0 names in that position (decision 2).

A document's verdict checks NS only after it is well-formed by XML 1.0, so every rejection names
an XML 1.0 rule when there is one.

**2. The names (NS §7).** Two predicates:

- `NS-P-7-QNAME`: every element and attribute name in the document matches [7] `QName`. An
  attribute name may also match [1] `NSAttName`. The names covered are those of:
  - start, end and empty-element tags;
  - the `doctypedecl` name;
  - `elementdecl` and `AttlistDecl` element names;
  - the names in content models (`cp`, `Mixed`);
  - `AttDef` attribute names.
- `NS-P-4-NCNAME`: every other token that XML 1.0 requires, for well-formedness, to match `Name`
  matches [4] `NCName`. A token that must match `Name` only for validity, such as an `ID` value,
  is not one of them. These are:
  - PI targets;
  - general and parameter entity names, in declarations and in references;
  - notation names, in `NotationDecl`, `NotationType` and `NDATA`.

"In the document" means the whole document as written, plus the text it reads (as in decision
0010):

- the document as written: the prolog (PI targets before the document element, the
  `doctypedecl` name), the internal subset, the document element, and the `Misc` after it (PI
  targets);
- inside the internal subset, the names of the references in an `EntityValue` or a default
  value (`&n;`, `%n;`): they are grammar tokens ([9], [10], [67] to [69]) whether or not the
  entity is ever read;
- the parameter entities' replacement texts read into the DTD (`dtd_text`);
- the replacement text of every entity the document reaches, read in its context (`reachable`).

Markup inside an entity value that is never read, such as `<p:b/>` in `<!ENTITY e "<p:b/>">`, is
not a token: it is checked only as `EntityValue` text. Both reference parsers accept that case.

**3. The constraints over bindings are stated over the document's tree.** Prefix Declared and
scoping (§6.1, §6.2) are about elements and their ancestors. That includes elements that come
from a replacement text (the first row of the second table). The constraints also count
namespace declarations defaulted from the DTD as read, and they compare normalized values (§2.3,
XML 1.0 §3.3.3, with the declared type, as in the `NMTOKEN` row). The spec's only expansion so
far (`doc_expansion`, decision 0006) is a flat string: character references become characters
and cannot be parsed again. So these four constraints need the document's element tree first:

- after entity expansion;
- with attributes defaulted from the DTD as read;
- with attribute values normalized.

That tree is the spec's `Ok(tree)` result (plan §4, steps 5 and 6) and the basis of the canonical
output (step 7). It gets its own decision record, 0012, before PR 5 below. Over that tree, with
`model::Element`:

- `NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES`. In a namespace declaration:
  - `xmlns:xml` may be declared only with `http://www.w3.org/XML/1998/namespace`;
  - no other prefix, and not the default, may be bound to that name;
  - `xmlns:xmlns` is never declared;
  - no prefix, and not the default, may be bound to `http://www.w3.org/2000/xmlns/`;
  - no element name has the prefix `xmlns`.

  Other prefixes starting with `xml` (in any case) are reserved but not errors (NS §3).
- `NSC-PREFIX-DECLARED`: every prefix of an element or attribute name, other than `xml` and
  `xmlns`, is declared on that element or an ancestor, in the tree.
- `NSC-NO-PREFIX-UNDECLARING`: no `xmlns:p` declaration, specified or defaulted, has an empty
  normalized value. `xmlns=""` is allowed and means no default namespace (§6.2).
- `NSC-ATTRIBUTES-UNIQUE`: no element has two attributes, specified or defaulted, with the same
  expanded name. Namespace names are compared as strings of characters (§2.3). The default
  namespace does not apply to attribute names.

The value comparisons make no URI checks. Relative URI references are allowed (deprecated by §2.2,
not forbidden).

**4. Order.** Within NS, the rules are checked in this order:

1. `NS-P-7-QNAME`;
2. `NS-P-4-NCNAME`;
3. the NSCs in the text's order: Reserved Prefixes, Prefix Declared, No Prefix Undeclaring,
   Attributes Unique.

**Rule IDs.** Six new ones, appended to `Rule`: `NS-P-7-QNAME`, `NS-P-4-NCNAME`,
`NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES`, `NSC-PREFIX-DECLARED`, `NSC-NO-PREFIX-UNDECLARING`
and `NSC-ATTRIBUTES-UNIQUE`.

## Alternatives considered

- **State the constraints over the document text, without a tree.** This would need a scanner
  that tracks the in-scope bindings through tags and entity references, together with the
  defaulted attributes and their normalized values. That is the tree in all but name, without a
  data model to state it in or to reuse for the canonical output.
- **Leave defaulted attributes out, as libxml2 does.** NS does not distinguish a specified
  attribute from a defaulted one. A non-validating processor reads the internal subset, and
  expat applies the constraints to the defaults. Leaving them out would accept `<!ATTLIST a
  xmlns:xml CDATA "u">`.
- **Check URI syntax, as libxml2 does.** NS §8 does not require it. Rejecting `u` + tab would add a
  rule the text does not have.
- **Treat a colon in an `elementdecl` or `AttDef` name as validity only.** NS [17] and [21] are
  grammar, and §7 places element and attribute names under `QName` for namespace
  well-formedness, not namespace validity. expat rejects them.

## The PRs

1. This record, for review.
2. New items: the NS productions and `NS-P-7-QNAME`, `NS-P-4-NCNAME` over the names as read, with
   their checkers and proofs. This covers 7 of ledger 0027's 23 tests (`rmt-ns10-013` to `-016`,
   `-042` to `-044`).
3. The harness:
   - the W3C suite runner adds the NS verdict;
   - the spikes that compare names compare against expat's namespace mode;
   - ledgers 0001 and 0004 are revisited.
4. Ledger entries for the libxml2 rows of the second table.
5. After decision 0012 (the tree): the four NSCs over it, with their checkers. This covers the
   other 16 tests of ledger 0027.
