# 0013: The canonical form

- **Status:** Accepted (#113). Implemented: points 1, 2 and 5 in `formats/xml/spec/src/canonical.rs` and
  `formats/xml/spec/src/interp/canonical.rs` (#114); point 6 in `formats/xml/oracle/examples/suite_check.rs` and
  `formats/xml/oracle/spike/xmlts_run.py`, with the results in `formats/xml/docs/conformance.md`. One difference from
  Clark's form is in the ledger: PIs in the internal subset (0033). A CR from an entity, which the
  spec keeps as Clark's form does, is written as LF by expat in PI data (0034) and by libxml2 in
  text and PI data (0035).
- **Date:** 2026-12-07
- **Plan step:** Phase 1, step 7 (plan §4): the canonical output form, "compatible with the
  canonical form used by the W3C suite's output tests", so that trees from all implementations
  can be compared byte for byte; and Phase 2, §5.1 step 2: `valid` and `invalid` tests "must
  match canonical output" where an output file exists

## Context

The spec's result for an accepted document is a `model::Document` (decision 0002; built by
decision 0012, point 6; `outcome::spec_document_result`). Nothing yet writes it out. So the W3C
suite run compares verdicts only (`formats/xml/docs/conformance.md`). Differential fuzzing (plan §5.2) needs a
form in which the spec's tree and the reference parsers' trees can be compared as bytes.

**The W3C suite's output files** are in James Clark's canonical XML, the form of his `xmltest`
tests and of expat's `xmlwf -d`. Of the in-scope tests (`formats/xml/oracle/spike/xmlts_run.py`'s scope),
262 have an output file (`OUTPUT`). 249 are in the *first* form; 13 are in the *second* form,
which adds a `<!DOCTYPE` with the document's notations (`valid-sa-069`, `-076`, `-090`, `-091`,
`sa02`, `ibm-valid-P29-ibm29v01.xml`, `-P56-ibm56v08.xml`, `-P57-ibm57v01.xml`, `-P58-ibm58v01.xml`,
`-P58-ibm58v02.xml`, `-P82-ibm82v01.xml`, `ibm-invalid-P58-ibm58i01.xml`, `-ibm58i02.xml`). None
of the 262 is a namespace test. Ten contain non-ASCII characters, written as UTF-8.

## What expat produces (`xmlwf -d`, expat 2.11.0)

Probed in the pinned image (`formats/xml/oracle/docker/expat`):

| Document | `xmlwf -d` |
|---|---|
| `<a z="1" b="2" xmlns:p="u" p:c="3" a="&#9;&#10;&#13;&quot;&lt;&gt;&amp;'"><?pi?><?q  d  ?>t&#9;&#13;&#10;"&gt;'<p:e/></a>` | `<a a="&#9;&#10;&#13;&quot;&lt;&gt;&amp;'" b="2" p:c="3" xmlns:p="u" z="1"><?pi ?><?q d  ?>t&#9;&#13;&#10;&quot;&gt;'<p:e></p:e></a>` |
| `<!DOCTYPE a [<!NOTATION n SYSTEM "s"><!ATTLIST a d CDATA "dv">]><?b x?><!--c--><a/><?c y?>` | `<?b x?><a d="dv"></a><?c y?>`; with `-N`, the second form: `<!DOCTYPE a [`, LF, `<!NOTATION n SYSTEM 's'>`, LF, `]>`, LF, then the same |
| `<a 𐀀="1" ｡="2" é="3"/>` (U+10000, U+FF61, U+E9) | `<a é="3" ｡="2" 𐀀="1"></a>` |

So, in the first form:

- no XML declaration, no document type declaration, no comments, and nothing between the items;
- an element is its start tag, its content and its end tag, even when empty;
- the attributes, namespace declarations among them, are sorted by name as written, in code
  point order (U+E9 < U+FF61 < U+10000; UTF-16 order would put U+10000 first);
- in text and in attribute values, `&`, `<`, `>`, `"`, tab, LF and CR are written as `&amp;`,
  `&lt;`, `&gt;`, `&quot;`, `&#9;`, `&#10;` and `&#13;`; every other character, `'` included, is
  written as itself;
- a PI is `<?`, its target, one space, its data and `?>`, the space even when the data is empty;
  its data is written as itself (`valid-sa-098`'s output has an LF in a PI);
- the PIs before and after the document element are written in place.

## Decision (proposed)

**1. The first form, as a spec function of the model.** A new module, `formats/xml/spec/src/canonical.rs`,
defines `canonical(d: model::Document) -> Seq<u32>`, James Clark's first canonical form as
expat writes it:

```text
canonical(d) = pis(d.misc_before_root) + element(d.root) + pis(d.misc_after_root)
element(e)   = "<" qname(e.name) atts(sorted(e.attributes + e.namespace_attributes)) ">"
               content(e.children) "</" qname(e.name) ">"
atts(as)     = for each a: " " qname(a.name) "=\"" escape(a.value) "\""
content(ns)  = for each node: Element → element; Text t → escape(t);
               Misc PI (t, d) → "<?" t " " d "?>"; Misc Comment → nothing
pis(ms)      = for each PI (t, d): "<?" t " " d "?>"; comments → nothing
qname(n)     = n.local, or n.prefix ":" n.local when it has a prefix
escape(c)    = & < > " tab LF CR as &amp; &lt; &gt; &quot; &#9; &#10; &#13;; others as themselves
```

`element` and `content` are structurally recursive over the element, as the tree's other
predicates are (AGENTS.md). Each piece cites James Clark's description of the form and the
Infoset property it writes.

**2. Attribute order.** `sorted` is an insertion sort by `qname` in code point order, written
out recursively so that the definition can be read and executed. A lemma states that its result
is ordered and a permutation of its input, so the reader need not check the sort itself.
Well-formedness leaves no two attributes of an element with the same `qname` (Unique Att Spec
and NS §6.3), so the order is total on them.

**3. Values come from the model as they are.** The model's attribute values are already
normalized (§3.3.3), defaulted attributes included (`specified` is not written), and its texts
are already merged with their line ends normalized (§2.11). The canonical form adds only the
escapes above. Because a CR can reach the tree only through `&#13;`, it is written back as
`&#13;`.

**4. The second form is not specified.** The model has no notations (decision 0002 left
Infoset §2.10 out: they matter only to validity). For the 13 tests whose output is in the second
form, the harness compares the spec's first form with the output file after removing its
document type declaration (`<!DOCTYPE`, through the `]>` and the LF after it) wherever it occurs:
in `ibm-valid-P29-ibm29v01.xml` it follows a PI. The conformance report lists those 13 as
compared that way. Adding notations to the model is left for a later
decision, if Phase 2 needs it.

Clark's form also writes the PIs inside the internal subset, in the first form as well: the
model, after Infoset §2.1, has none. `ibm-valid-P29-ibm29v01.xml` is the one such test with an output
file; the harness lists that one PI as a known difference ([ledger 0033](../ledger/0033.md)),
removes it from the expected output, and compares the rest of the output exactly.

**5. The checker.** `interp/canonical.rs` writes a `DocumentX` out (`canonical_x`), with
`ensures forall|d| doc_ok(x, d) ==> r@ == canonical(d)`: the form of every model document that
the `DocumentX` stands for (`interp::docmodel::doc_ok`). The
end-to-end checker's result already carries the `DocumentX` (`interp::outcome::document_result`),
so the harness can write out every accepted document.

**6. The harness compares outputs.** `formats/xml/oracle/examples/suite_check.rs` prints, for an accepted
document, its canonical form as code points after the verdict. `formats/xml/oracle/spike/xmlts_run.py`
compares it with the test's output file, decoded as UTF-8, for every `valid` and `invalid` test
that has one. A difference is a disagreement, triaged in the ledger like a wrong verdict.
`formats/xml/docs/conformance.md` reports output agreement next to verdict agreement.

No rule ID is added: the canonical form says nothing about whether a document is well-formed.

## Alternatives considered

- **W3C Canonical XML 1.0 (C14N)**, which `xmllint --c14n` writes. It is not the suite's form: it
  keeps comments optionally, writes namespace declarations before other attributes and sorts
  attributes by namespace URI, and escapes differently (`&#xD;`, no `&gt;` in attributes). The
  suite's output files could not be compared with it.
- **Compare trees, not bytes**, by parsing each output file. That puts a second, unverified XML
  parser in the harness, and plan §4 step 7 asks for a byte-for-byte comparison.
- **Specify the second form too.** It needs notations in the model and the document type
  declaration's name, for 13 tests and no well-formedness rule. Point 4 compares those tests on
  the rest of their output instead.
- **Sort in UTF-16 order**, as a Java implementation of Clark's form would. It differs from code
  point order only for names with characters above U+FFFF, and expat, the reference this form
  is compared with in fuzzing, uses code point order.

## The PRs

1. This record, for review.
2. New items: `canonical.rs` (point 1, with the sort of point 2 and its lemma), the checker
   `canonical_x` (point 5), equal to `canonical`, and tests against the examples
   above and a sample of the suite's output files.
3. The harness (point 6): `suite_check.rs` writes out accepted documents; `xmlts_run.py` compares
   outputs, with point 4 for the second form; `formats/xml/docs/conformance.md` reports output agreement;
   ledger entries for any disagreement.
