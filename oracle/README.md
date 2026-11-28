# oracle

Conformance harness and differential runner (plan §5). The Rust crate here
(`pruvo-oracle`) is empty for now.

## Reference implementations

`docker/<name>/Dockerfile` builds each reference parser from a pinned, checksum-verified
source tarball (versions in [PINS.md](../PINS.md)) on a digest-pinned Debian base. Always
run them with networking disabled:

```bash
docker build -t pruvo-oracle-libxml2 oracle/docker/libxml2
docker run --rm --network none -i pruvo-oracle-libxml2 xmllint --noout --nonet - < doc.xml

docker build -t pruvo-oracle-expat oracle/docker/expat
docker run --rm --network none -i pruvo-oracle-expat xmlwf < doc.xml

docker build -t pruvo-oracle-xerces-c oracle/docker/xerces-c
docker run --rm --network none -v "$PWD:/w:ro" pruvo-oracle-xerces-c SAX2Count /w/doc.xml
```

Each exits 0 on a well-formed document and non-zero otherwise. The common CLI contract
(input bytes in, `accept + canonical tree` or `reject` out) is Phase 2 work.

## W3C XML Conformance Test Suite

`scripts/fetch-xmlts.sh` downloads the pinned suite into `oracle/xmlts/` (not committed)
and verifies its checksum. The catalog is `oracle/xmlts/xmlconf.xml`.
