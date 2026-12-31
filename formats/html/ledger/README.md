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
