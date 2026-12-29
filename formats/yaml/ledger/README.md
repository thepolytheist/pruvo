# YAML's validation ledger

Every disagreement between YAML's spec, its test suite and the reference parsers, and every reading of
the standard that needed a choice. The classes and the template are those of
[XML's ledger](../../xml/ledger/README.md).

| Entry | Summary | Class |
|---|---|---|
| [0001](0001.md) | `|` without an indentation indicator | STD-AMBIGUITY |
| [0002](0002.md) | `nb-single-text` is printed without its parameter `n` | STD-AMBIGUITY |
| [0003](0003.md) | `in-flow` is used in two forms | STD-AMBIGUITY |
| [0004](0004.md) | The line after a byte order mark | STD-AMBIGUITY |
| [0005](0005.md) | A block scalar whose last line has no line break | STD-AMBIGUITY |
| [0006](0006.md) | An indentation indicator at the top level | STD-AMBIGUITY |
| [0007](0007.md) | Texts that the productions read in two ways | STD-AMBIGUITY |
| [0008](0008.md) | A comment after a directive | STD-AMBIGUITY |
| [0009](0009.md) | A byte order mark inside a document | IMPL-BUG:libfyaml, eemeli/yaml, snakeyaml-engine, libyaml |
| [0010](0010.md) | Tabs before a node or a block scalar's text | STD-AMBIGUITY |
| [0011](0011.md) | A line of a double-quoted scalar with only an escaped line break | STD-AMBIGUITY |
| [0012](0012.md) | Tags that are not local and have no URI scheme | IMPL-BUG:libfyaml, saphyr, eemeli/yaml, snakeyaml-engine, libyaml |
| [0013](0013.md) | `!` in the suffix of a tag shorthand | IMPL-BUG:libfyaml, snakeyaml-engine, libyaml |
| [0014](0014.md) | `:` before a bracket in a flow collection | IMPL-BUG:libfyaml, eemeli/yaml, snakeyaml-engine |
| [0015](0015.md) | A tag or an anchor that touches a bracket | IMPL-BUG:libfyaml, saphyr, eemeli/yaml |
| [0016](0016.md) | A verbatim tag that touches the `:` of its key | STD-AMBIGUITY |
| [0017](0017.md) | A key of a flow mapping and its `:` on different lines | IMPL-BUG:libfyaml, snakeyaml-engine, libyaml |
| [0018](0018.md) | A plain scalar that starts with `:` after a space in a flow collection | IMPL-BUG:libfyaml, snakeyaml-engine, libyaml |
| [0019](0019.md) | `?` or `-` before a flow indicator | IMPL-BUG:libfyaml, saphyr, eemeli/yaml, snakeyaml-engine, libyaml |
| [0020](0020.md) | A block collection on the line of an implicit key | IMPL-BUG:libfyaml, saphyr, eemeli/yaml |
| [0021](0021.md) | Characters that are not printable | IMPL-BUG:libfyaml, saphyr, eemeli/yaml |
| [0022](0022.md) | `...` where no document is open | IMPL-BUG:eemeli/yaml, snakeyaml-engine, libyaml |
| [0023](0023.md) | A block scalar at the top level whose text is not indented | IMPL-BUG:libfyaml, snakeyaml-engine, libyaml |
| [0024](0024.md) | What libfyaml reads in another way | IMPL-BUG:libfyaml |
| [0025](0025.md) | What saphyr reads in another way | IMPL-BUG:saphyr |
| [0026](0026.md) | What eemeli/yaml reads in another way | IMPL-BUG:eemeli/yaml |
| [0027](0027.md) | What snakeyaml-engine and libyaml read in another way | IMPL-BUG:snakeyaml-engine, libyaml |
| [0028](0028.md) | Lines of a flow node that are not indented | IMPL-BUG:libfyaml, saphyr, eemeli/yaml, snakeyaml-engine, libyaml |
| [0029](0029.md) | An entry of a block mapping or a flow collection with no key | IMPL-BUG:libfyaml, eemeli/yaml, snakeyaml-engine, libyaml |
| [0030](0030.md) | `?` with nothing after it in a flow sequence | IMPL-BUG:saphyr, eemeli/yaml, libyaml |
| [0031](0031.md) | A comment that touches what is before it | IMPL-BUG:libfyaml, saphyr, snakeyaml-engine, libyaml |
| [0032](0032.md) | Two escaped surrogates that make one character | STD-AMBIGUITY |
| [0033](0033.md) | Lines of spaces in a block scalar with no text | IMPL-BUG:libfyaml, eemeli/yaml, snakeyaml-engine |
| [0034](0034.md) | An alias inside the node that it names | OUT-OF-SCOPE |
| [0035](0035.md) | A scalar with a tag that the Core schema does not define | STD-AMBIGUITY |
| [0036](0036.md) | Which keys are equal | IMPL-BUG:saphyr, eemeli/yaml, snakeyaml-engine, js-yaml |
| [0037](0037.md) | A tag of the Core schema on a node that it does not allow | IMPL-BUG:saphyr, snakeyaml-engine, js-yaml |
| [0038](0038.md) | What saphyr takes for another value | IMPL-BUG:saphyr |
| [0039](0039.md) | What eemeli/yaml takes for another value | IMPL-BUG:eemeli/yaml |
| [0040](0040.md) | What snakeyaml-engine takes for another value | IMPL-BUG:snakeyaml-engine |
| [0041](0041.md) | What js-yaml takes for another value | IMPL-BUG:js-yaml |
