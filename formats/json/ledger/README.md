# JSON's validation ledger

Every disagreement between JSON's spec, its test suite and the reference parsers, and every reading of
the standard that needed a choice. The classes and the template are those of
[XML's ledger](../../xml/ledger/README.md).

| Entry | Summary | Class |
|---|---|---|
| [0001](0001.md) | Whether a bare `/` may appear in a string: the published rule against erratum 5318 | STD-AMBIGUITY |
| [0002](0002.md) | yyjson and RapidJSON reject a lone surrogate escape | STD-AMBIGUITY |
| [0003](0003.md) | RapidJSON rejects an exponent too large for binary64, even when numbers are read as text | STD-AMBIGUITY |
| [0004](0004.md) | RapidJSON stops at a zero byte after the value and accepts the text | IMPL-BUG:rapidjson |
