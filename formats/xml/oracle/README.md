# oracle

Conformance harness and differential runner (plan §5). The Rust crate here
(`pruvo-xml-oracle`) is empty for now.

## Reference implementations

`docker/<name>/Dockerfile` builds each reference parser from a pinned, checksum-verified
source tarball (versions in [PINS.md](../../../PINS.md)) on a digest-pinned Debian base. Always
run them with networking disabled:

```bash
docker build -t pruvo-oracle-libxml2 formats/xml/oracle/docker/libxml2
docker run --rm --network none -i pruvo-oracle-libxml2 xmllint --noout --nonet - < doc.xml

docker build -t pruvo-oracle-expat formats/xml/oracle/docker/expat
docker run --rm --network none -i pruvo-oracle-expat xmlwf < doc.xml

docker build -t pruvo-oracle-xerces-c formats/xml/oracle/docker/xerces-c
docker run --rm --network none -v "$PWD:/w:ro" pruvo-oracle-xerces-c SAX2Count /w/doc.xml
```

Each exits 0 on a well-formed document and non-zero otherwise.

Each image also has `pruvo-canon` (`docker/<name>/canon.c`, or `canon.cpp` for Xerces-C), the
common contract for differential runs (plan §5.2): one document per line on stdin, as
hexadecimal bytes, and one line per document on stdout, `ok<TAB><canonical form as hexadecimal
UTF-8>` or `reject<TAB><message>`. The canonical form is decision 0013's, without the PIs of the
DTD (ledger 0033). `spike/canon_diff.py` runs the spec and the three parsers on the same
documents and groups their disagreements:

```bash
printf '<a/>' | od -An -tx1 | tr -d ' \n' | docker run --rm --network none -i pruvo-oracle-expat pruvo-canon
python3 formats/xml/oracle/spike/canon_diff.py          # the W3C suite's tests in scope; or give files
```

## W3C XML Conformance Test Suite

`scripts/fetch-xmlts.sh` downloads the pinned suite into `formats/xml/oracle/xmlts/` (not committed)
and verifies its checksum. The catalog is `formats/xml/oracle/xmlts/xmlconf.xml`.
