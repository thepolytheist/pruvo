# TOML's validation ledger

Every disagreement between TOML's spec, its test suite and the reference parsers, and every reading of
the standard that needed a choice. The classes and the template are those of
[XML's ledger](../../xml/ledger/README.md).

| Entry | Summary | Class |
|---|---|---|
| [0001](0001.md) | Whether a dotted key may extend a table that a header only implied | STD-AMBIGUITY |
| [0002](0002.md) | A leading byte order mark | STD-AMBIGUITY |
| [0003](0003.md) | Second 60 in any minute | STD-AMBIGUITY |
| [0004](0004.md) | Integers beyond 64 bits | STD-AMBIGUITY |
| [0005](0005.md) | A float too large for binary64 | STD-AMBIGUITY |
| [0006](0006.md) | Year 0000 | IMPL-BUG:tomli |
| [0007](0007.md) | BurntSushi/toml accepts offsets that do not exist | IMPL-BUG:burntsushi |
| [0008](0008.md) | BurntSushi/toml lets a header or a key into tables that are closed to it | IMPL-BUG:burntsushi |
| [0009](0009.md) | toml-rs lets a dotted key into an array of tables | IMPL-BUG:toml-rs |
| [0010](0010.md) | toml-rs accepts a newline beside the `=` in an inline table | IMPL-BUG:toml-rs |
| [0011](0011.md) | BurntSushi/toml loses values beside an empty key | IMPL-BUG:burntsushi |
| [0012](0012.md) | BurntSushi/toml loses a key when an earlier element holds an array there | IMPL-BUG:burntsushi |
| [0013](0013.md) | BurntSushi/toml accepts three quotation marks before the end of a string | IMPL-BUG:burntsushi |
