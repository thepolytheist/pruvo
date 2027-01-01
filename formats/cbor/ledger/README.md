# CBOR's validation ledger

Every disagreement between CBOR's spec, the RFC's examples and other parsers, and every reading of the standard that
needed a choice. The classes and the template are those of [XML's ledger](../../xml/ledger/README.md).

| Entry | Summary | Class |
|---|---|---|
| [0001](0001.md) | Whether the integer 5 and the bignum 5 are the same map key: the published rule against errata 9409 and 9435 | STD-AMBIGUITY |
| [0002](0002.md) | A bignum that would fit in an integer passes the deterministic check, since tags are not interpreted | STD-AMBIGUITY |
