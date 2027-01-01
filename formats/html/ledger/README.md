# HTML's validation ledger

Every disagreement between HTML's spec, its test suites and the reference parsers, and every reading of
the standard that needed a choice. The classes and the template are those of
[XML's ledger](../../xml/ledger/README.md).

| Entry | Summary | Class |
|---|---|---|
| [0001](0001.md) | When the error of a character in the input stream is reported | STD-AMBIGUITY |
| [0002](0002.md) | An end tag with both attributes and a self-closing flag | STD-AMBIGUITY |
| [0003](0003.md) | parse5 reads `<?a>` as a comment | IMPL-BUG:parse5 |
| [0004](0004.md) | lexbor reports a duplicate attribute at the end of its tag | IMPL-BUG:lexbor |
| [0005](0005.md) | validator.nu repeats the last numeric character reference at a final `&#` | IMPL-BUG:validator.nu |
| [0006](0006.md) | validator.nu loses a comment that ends the input inside `<![CDATA[` | IMPL-BUG:validator.nu |
| [0007](0007.md) | parse5 does not report an unknown named character reference in an attribute | IMPL-BUG:parse5 |
| [0008](0008.md) | lexbor loses the identifier of a DOCTYPE named `public` or `system` | IMPL-BUG:lexbor |
| [0009](0009.md) | validator.nu replaces U+0000 in the data of a processing instruction | IMPL-BUG:validator.nu |
| [0010](0010.md) | A reference tokenizer departs from the standard; the details are withheld | IMPL-BUG |
| [0011](0011.md) | The tree builder did not count U+000D as whitespace | SPEC-BUG |
| [0012](0012.md) | A DOCTYPE for HTML 4.01 with an empty system identifier | IMPL-BUG:html5ever, IMPL-BUG:validator.nu, IMPL-BUG:parse5 |
| [0013](0013.md) | lexbor keeps `<sup>` in SVG and MathML | IMPL-BUG:lexbor |
| [0014](0014.md) | lexbor puts a comment in an SVG title after `</body>` under `<html>` | IMPL-BUG:lexbor |
| [0015](0015.md) | lexbor closes a `<colgroup>` at a misplaced DOCTYPE | IMPL-BUG:lexbor |
| [0016](0016.md) | html5ever and validator.nu join a table's characters across a DOCTYPE | IMPL-BUG:html5ever, IMPL-BUG:validator.nu |
| [0017](0017.md) | html5ever keeps an `<input>` in a fragment for a `<select>` | IMPL-BUG:html5ever |
| [0018](0018.md) | A `<form>` inside a form in a template's contents | IMPL-BUG:html5ever, IMPL-BUG:validator.nu, IMPL-BUG:parse5 |
| [0019](0019.md) | html5ever does not count MathML and SVG elements as special, nor `annotation-xml` as a scope | IMPL-BUG:html5ever |
| [0020](0020.md) | html5ever keeps a newline after `<pre>` when a parse error comes between | IMPL-BUG:html5ever |
| [0021](0021.md) | A `<frameset>` after a template and a paragraph | IMPL-BUG:html5ever, IMPL-BUG:parse5 |
| [0022](0022.md) | validator.nu drops U+0000 where it is not ignored | IMPL-BUG:validator.nu |
| [0023](0023.md) | parse5 gives one U+FFFD for several U+0000 in foreign content | IMPL-BUG:parse5 |
| [0024](0024.md) | validator.nu counts `<dialog>` as special | IMPL-BUG:validator.nu |
| [0025](0025.md) | validator.nu does not see that a fragment is inside a form | IMPL-BUG:validator.nu |
| [0026](0026.md) | parse5 reads a `<noscript>` fragment as text when scripting is off | IMPL-BUG:parse5 |
| [0027](0027.md) | parse5 drops most tags in a `<select>` | IMPL-BUG:parse5 |
| [0028](0028.md) | parse5 does not count `<search>` as special | IMPL-BUG:parse5 |
| [0029](0029.md) | parse5 reads `<![CDATA[` as a comment at an integration point | IMPL-BUG:parse5 |
| [0030](0030.md) | validator.nu's `</br>` and `</p>` | IMPL-BUG:validator.nu |
| [0031](0031.md) | Parts of tables directly in a template | IMPL-BUG:html5ever, IMPL-BUG:validator.nu, IMPL-BUG:parse5 |
| [0032](0032.md) | validator.nu handles a space apart from the characters after it | IMPL-BUG:validator.nu |
| [0033](0033.md) | validator.nu takes `</body>` in a `<select>` | IMPL-BUG:validator.nu |
| [0034](0034.md) | lexbor and validator.nu close a MathML `<option>` with a form | IMPL-BUG:lexbor, IMPL-BUG:validator.nu |
| [0035](0035.md) | parse5 closes a row at an end tag of a section that is not open | IMPL-BUG:parse5 |
| [0036](0036.md) | lexbor and `<input type=hidden>` | IMPL-BUG:lexbor |
| [0037](0037.md) | End tags at the top of a fragment for SVG or MathML | IMPL-BUG:html5ever, IMPL-BUG:validator.nu |
| [0038](0038.md) | validator.nu stops at SVG and MathML when it resets the insertion mode | IMPL-BUG:validator.nu |
| [0039](0039.md) | validator.nu does not move the bookmark in the adoption agency algorithm | IMPL-BUG:validator.nu |
| [0040](0040.md) | parse5 does not know `feDropShadow` | IMPL-BUG:parse5 |
| [0041](0041.md) | html5ever counts `<isindex>` as special | IMPL-BUG:html5ever |
| [0042](0042.md) | validator.nu closes a section of an outer table | IMPL-BUG:validator.nu |
| [0043](0043.md) | A template that patches the page had no tree; now it has | OUT-OF-SCOPE |
| [0044](0044.md) | A patch whose template has no end tag: its markers stay | SUITE-BUG |
| [0045](0045.md) | `shadowrootmode` keeps a template from patching | SUITE-BUG |
| [0046](0046.md) | A `<selectedcontent>` in a `<select>` had no tree | OUT-OF-SCOPE |
| [0047](0047.md) | lexbor and Chrome 159 fill `<selectedcontent>` by older rules | IMPL-BUG:lexbor |
| [0048](0048.md) | lexbor fills a fragment's `<selectedcontent>` only at `</select>` | IMPL-BUG:lexbor |
| [0049](0049.md) | Chrome 159 chooses an option with `size="0"` | IMPL-BUG:Chrome |
