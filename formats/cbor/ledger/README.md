# CBOR's validation ledger

Every disagreement between CBOR's spec, the RFC's examples and other parsers, and every reading of the standard that
needed a choice. The classes and the template are those of [XML's ledger](../../xml/ledger/README.md).

| Entry | Summary | Class |
|---|---|---|
| [0001](0001.md) | Whether the integer 5 and the bignum 5 are the same map key: the published rule against errata 9409 and 9435 | STD-AMBIGUITY |
| [0002](0002.md) | A bignum that would fit in an integer passes the deterministic check, since tags are not interpreted | STD-AMBIGUITY |
| [0003](0003.md) | EverCBOR does not read floating-point numbers | OUT-OF-SCOPE |
| [0004](0004.md) | EverCBOR's general parser does not read indefinite lengths | OUT-OF-SCOPE |
| [0005](0005.md) | Vest and ciborium pass duplicate keys on | CONFIG |
| [0006](0006.md) | Vest's deterministic format checks only some of the rules | OUT-OF-SCOPE |
| [0007](0007.md) | fxamacker/cbor and cbor2 do not see that two NaN keys are equal | IMPL-BUG:fxamacker, IMPL-BUG:cbor2 |
| [0008](0008.md) | A signaling NaN becomes a quiet one | STD-AMBIGUITY |
| [0009](0009.md) | fxamacker/cbor, cbor2 and ciborium interpret tags | CONFIG |
| [0010](0010.md) | fxamacker/cbor and ciborium read `undefined` as `null` | CONFIG |
| [0011](0011.md) | cbor2 takes keys of different types for equal | IMPL-BUG:cbor2 |
| [0012](0012.md) | fxamacker/cbor refuses some types of keys | CONFIG |
| [0013](0013.md) | ciborium accepts two kinds of malformed input | IMPL-BUG:ciborium |
| [0014](0014.md) | ciborium refuses most simple values | IMPL-BUG:ciborium |
