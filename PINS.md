# Pinned references

Every external input this project depends on, pinned to an exact version and checksum
(Phase 0, step 0.3 in [docs/plan.md](docs/plan.md)). Recorded 2026-11-28.

**Rules**

- Every version, commit and SHA-256 used in the build, the CI workflows, `scripts/` or
  `formats/xml/oracle/docker/` must also appear in this file. `cargo test` enforces this (`tests/pins.rs`).
- Upgrading a pin is its own PR: change the value here and everywhere it is used, in one
  commit, with the reason. Verus and Rust are upgraded together, since each Verus release
  requires one exact Rust toolchain.
- Never bump a pin and change the spec or proofs in the same PR.

## Standards

The spec encodes these documents. Recommendation URLs are dated and immutable. Errata pages
change over time; the hash records the copy reviewed on the date above.

| Document | URL | SHA-256 of the page as retrieved |
|---|---|---|
| XML 1.0 (Fifth Edition), W3C Recommendation 26 November 2008 | https://www.w3.org/TR/2008/REC-xml-20081126/ | `f58a4b9e1e5b8bac13fb55c4e5c7c8c5e2c176aa45ee68e2f1ab2498511927ec` |
| Namespaces in XML 1.0 (Third Edition), W3C Recommendation 8 December 2009 | https://www.w3.org/TR/2009/REC-xml-names-20091208/ | `b4a649e5fdab9852d68eca21442481599164949bcdee5549f2ec7e38fb3cd3a8` |
| Errata for XML 1.0 (Fifth Edition) | https://www.w3.org/XML/xml-V10-5e-errata | `385dfaa3b3500c1fc6b0a500abf1e180c8b8a0faf9298e6e1a9004a2da9a1311` |
| Errata for Namespaces in XML 1.0 (Third Edition) | https://www.w3.org/XML/2009/xml-names-errata | `c9e96fc7e9eb5f798effc9e29f703d59319b1df41be8babb4cf1c1bd4a554e12` |
| XML Information Set (Second Edition), W3C Recommendation 4 February 2004 (basis of the data model; retrieved 2026-11-28) | https://www.w3.org/TR/2004/REC-xml-infoset-20040204/ | `316b1b0df49a40dd4cab7ea403dd4f9e5f0d073803b2a7663ebddc33fffebc3e` |

HTML's spec encodes a commit of a standard that changes all the time, and the data file of its named
character references. The names of the markers of patching come from two more documents.

| Document | Commit or URL | SHA-256 |
|---|---|---|
| HTML Standard ([whatwg/html](https://github.com/whatwg/html), 2026-12-21) | `dfb63a41172a0a91253f9165cf6db69cd6a396ca` | git checks the content |
| DOM Standard ([whatwg/dom](https://github.com/whatwg/dom)), §4.13 | `b86566b9cb3a6bd21feaf0ebc9e8c61a78f68111` | git checks the content |
| Associating Style Sheets with XML documents 1.0 (Second Edition), W3C Recommendation 28 October 2010, §3 (retrieved 2027-01-01) | https://www.w3.org/TR/2010/REC-xml-stylesheet-20101028/ | `a0e1a5198a21c2aa4b623fc35b3c890d6e51c6c14ee126aed71cf3b93157515a` |
| Named character references (retrieved 2026-12-29) | https://html.spec.whatwg.org/entities.json | `d741d877ac77c4194c4ad526b5b4a19aef8dfe411ab840a466891cdbb9f362e6` |

CBOR's spec encodes an RFC, which never changes once published. Its errata are listed in
[CBOR's scope record](formats/cbor/docs/0001-scope.md), section 1.

| Document | URL | SHA-256 |
|---|---|---|
| RFC 8949, Concise Binary Object Representation (CBOR), December 2020 (retrieved 2027-01-01) | https://www.rfc-editor.org/rfc/rfc8949.txt | `f1164a5b31a39350ad46abe29b83575eb933ca6c45366989c118b6b1058a214a` |

## Test suite

| Item | Version | Source | SHA-256 |
|---|---|---|---|
| W3C XML Conformance Test Suite | `20130923` | https://www.w3.org/XML/Test/xmlts20130923.tar.gz | `9b61db9f5dbffa545f4b8d78422167083a8568c59bd1129f94138f936cf6fc1f` |

Fetched on demand into `formats/xml/oracle/xmlts/` (not committed) by `scripts/fetch-xmlts.sh`, which
checks the hash.

| Item | Commit | Source |
|---|---|---|
| JSONTestSuite | `1ef36fa01286573e846ac449e8683f8833c5b26a` | https://github.com/nst/JSONTestSuite |
| toml-test | `96fd088448ec0f4d9f061c730ed7854399c46faf` | https://github.com/toml-lang/toml-test |
| YAML test suite (branch `data`) | `6ad3d2c62885d82fc349026c136ef560838fdf3d` | https://github.com/yaml/yaml-test-suite |
| html5lib-tests | `c5495c539ca8a79c3c5107f5f14010bcff9a35d5` | https://github.com/html5lib/html5lib-tests |
| Web Platform Tests, `html/syntax/parsing/resources/` | `78a1eea8e20fdf58c2ab1064f68964bd1837fefb` | https://github.com/web-platform-tests/wpt |

Fetched on demand into `formats/json/JSONTestSuite/`, `formats/toml/toml-test/`,
`formats/yaml/yaml-test-suite/`, `formats/html/html5lib-tests/` and `formats/html/wpt/` (not committed) by
`scripts/fetch-jsontestsuite.sh`, `scripts/fetch-toml-test.sh`, `scripts/fetch-yaml-test-suite.sh`,
`scripts/fetch-html5lib-tests.sh` and `scripts/fetch-wpt.sh`, by commit, so git checks the content.

## Toolchain

| Item | Version | Commit / source | SHA-256 |
|---|---|---|---|
| Verus | `0.2026.11.27.bfffda9` (rolling release) | `bfffda99218c0bf236937175f2acd69ba9219096` | `ecb3f50d1324d0beb00cb7b05d79f67e9993f7f1e7ca9fdd685f0d9382320bf4` (`verus-0.2026.11.27.bfffda9-x86-linux.tar.gz`, this repository's copy; see below) |
| vstd (Verus standard library) | same commit as Verus | git dependency in `Cargo.toml` | locked in `Cargo.lock` |
| Z3 (bundled with Verus) | `4.16.0` | inside the Verus release | covered by the Verus archive hash |
| Rust | `1.100.0` | required by the Verus release; `rust-toolchain.toml` | managed by rustup |

Verus is installed into `.verus/` (not committed) by `scripts/install-verus.sh`, which checks
the hash.

The archive is a copy in [this repository's
releases](https://github.com/thepolytheist/pruvo/releases/tag/verus-0.2026.11.27.bfffda9): on
2026-12-27 upstream's `verus-0.2026.11.27.bfffda9-x86-linux.zip` (SHA-256
`0ad50c28ce0bc032b327f52e4df199395761cd907569a7eaa7ec967521e0e7ab`) answered 404. The copy was
packed from CI's cache, whose files `install-verus.sh` had unpacked from that zip after checking
its hash. Upstream seems to
remove older rolling releases (that of 2026-12-21 was gone too), so a Verus upgrade should save its
own copy.

The mutation fuzzer (`formats/xml/fuzz/mutation/`, plan §5.2) is its own crate outside the workspace, because
cargo-fuzz needs a nightly toolchain. It does not build the spec for verification, only for
fuzzing:

| Item | Version | Where |
|---|---|---|
| Rust nightly | `nightly-2026-11-20` (rustc 1.102.0-nightly 6905905bb) | `formats/xml/fuzz/mutation/rust-toolchain.toml` |
| cargo-fuzz | `0.13.2` | `cargo install cargo-fuzz --version 0.13.2 --locked` |
| libfuzzer-sys | `0.4.10` | `formats/xml/fuzz/mutation/Cargo.toml`, locked in `formats/xml/fuzz/mutation/Cargo.lock` |

## Allocator

Rust's allocator in `libpruvo_xml_ffi` and `pruvo-xmllint`, and in the benchmark's `bench_parse`
([decision 0030](formats/xml/docs/0030-rust-allocator.md)). The fuzz targets and the preload
library use the system allocator. Built from source by `libmimalloc-sys` with the `cc` crate.

| Item | Version | Where | Checksum (crates.io, in `Cargo.lock`) |
|---|---|---|---|
| mimalloc (Rust crate) | `3.7.3` | `Cargo.toml` (`=3.7.3`, default features off) | `e946aba5f3f43cc5637f603fb533f7506a17908d3a0a23a9c034892fb6602217` |
| libmimalloc-sys | `3.7.3` | locked in `Cargo.lock` | `0c332fe7553efa50a4235f786c4d1c4f84c7d22ad125e0d5eeaaaf2bea28bbd2` |
| mimalloc (C library, bundled in libmimalloc-sys) | `3.7.3` | `mimalloc/` of libmimalloc-sys | covered by its crate checksum |
| cc (builds the C library) | `1.16.0` | locked in `Cargo.lock` | `7739e4728d64ba8d226aaa7b43327ae0f9c96845bd55e846e2611132900b3be4` |
| rustversion (a build dependency of both mimalloc crates) | `1.0.23` | locked in `Cargo.lock` | `cf54715a573b99ac80df0bc206da022bcd442c974952c7b9720069370852e21f` |
| find-msvc-tools (a dependency of cc) | `0.1.18` | locked in `Cargo.lock` | `4bdf85a5bc8b49a7a104626cda0d7687a65acf630529b5486b88f92a0d1160c1` |
| shlex (a dependency of cc) | `2.0.1` | locked in `Cargo.lock` | `f8fadd59c855ef2080decdef8ff161eb6661b86933c9d82e5ba29dc602a55aba` |

## Reference implementations

Built from source in `formats/xml/oracle/docker/<name>/Dockerfile`, configured for non-validating
parsing with no network access. Run them with `docker run --network none`.

| Library | Version | Upstream tag → commit | Source tarball | SHA-256 |
|---|---|---|---|---|
| libxml2 | `2.15.4` | `v2.15.4` → `96498992efa48d52b0e8b83058bd88dbdaf153c1` | https://download.gnome.org/sources/libxml2/2.15/libxml2-2.15.4.tar.xz | `98087fd181d9070724f3fbc65c7377db03038eb92bd882374daff44940138821` |
| expat | `2.11.0` | `R_2_11_0` → `bbdb35e85b68284cb20ad8876c56e9b80175babb` | https://github.com/libexpat/libexpat/releases/download/R_2_11_0/expat-2.11.0.tar.xz | `61e7614b602201c28a189dafee78f5bceaee192bbde46a930752ff09cf5542fa` |
| Xerces-C++ | `3.3.0` | `v3.3.0` → `31b4b3a06105dcd607db9fda9d1883ad7e489bfe` | https://archive.apache.org/dist/xerces/c/3/sources/xerces-c-3.3.0.tar.xz | `a83e12af82dc4fea09c592979fdbb6f206eeaa968562d7d18a0a4dd032c51267` |

| Image | Reference |
|---|---|
| Base image for all three | `debian:trixie-slim@sha256:8aa5a7bf5a1955bddbe7d74fcdd0b91ab30e74362a8b73af672b0481b35b44a0` (Debian 13.8) |

## JSON reference parsers

What JSON's parser is compared with (`formats/json/fuzz/`). The first two are fetched by commit and
built by `scripts/fetch-json-refs.sh` into `formats/json/fuzz/build/` (not committed), so git checks
the content.

| Item | Version | Commit | Source |
|---|---|---|---|
| yyjson | `0.13.0` | `6447536015f3d600f3d65323b10976103b337ca7` | https://github.com/ibireme/yyjson |
| RapidJSON | `master` on 2026-10-29 (its last release, 1.1.0, is from 2016) | `297637bc0a0f00dc504dbc1a47ebdaa577f8ae19` | https://github.com/Tencent/rapidjson |
| Python's `json` | `3.13` | the interpreter that runs `run.py`, which prints its full version | n/a |

[The check of serde_json](docs/parser-checks/serde_json-1.0.158.md) uses this one. Cargo checks it against
`formats/json/fuzz/refs/serde-json/Cargo.lock`.

| Item | Version | Checksum | Source |
|---|---|---|---|
| serde_json | `1.0.158` | `32677bed4724cf5acfc0a6e253be59bdf934239bd35e0e5f7c67966db69bf39a` | https://crates.io/crates/serde_json |

## TOML reference parsers

What TOML's parser is compared with (`formats/toml/fuzz/`), fetched and built by
`scripts/fetch-toml-refs.sh` into `formats/toml/fuzz/build/` (not committed). Git checks tomli and toml++
against the commits. Cargo and Go check the other two against the `Cargo.lock` and `go.sum` in
`formats/toml/fuzz/refs/`.

| Item | Version | Commit or checksum | Source |
|---|---|---|---|
| tomli | `2.5.0` | `a2a578949199336ebc3884eeba4aede87da41ef2` | https://github.com/hukkin/tomli |
| toml-rs (crate `toml`) | `1.2.3` | `26b1f26e9485c1fa43ee89fe76e9f3fb9e2e52bb227f8594b4d687496b83d073` | https://crates.io/crates/toml |
| toml++ | `master` when pinned | `a83e36dcb7efcd5490f4e4382a37c3417a07db41` | https://github.com/marzer/tomlplusplus |
| BurntSushi/toml | `v1.6.0` | `h1:dRaEfpa2VI55EwlIW72hMRHdWouJeRF7TPYhI+AUQjk=` | https://github.com/BurntSushi/toml |

## YAML reference parsers

What YAML's parser and loader are compared with (`formats/yaml/fuzz/`), fetched and built by
`scripts/fetch-yaml-refs.sh` into `formats/yaml/fuzz/build/` (not committed). Git checks libfyaml and libyaml
against the commits, Cargo and npm check saphyr, eemeli/yaml and js-yaml against the lock files in
`formats/yaml/fuzz/refs/`, and the script checks snakeyaml-engine's archive.

| Item | Version | Commit or checksum | Source |
|---|---|---|---|
| libfyaml | `1.0.0-rc2` | `096a91a6c7199ace63756c1a2c7e44b7f0c52432` | https://github.com/pantoniou/libfyaml |
| saphyr (crates `saphyr-parser` and `saphyr`) | `master` when pinned | `8fa9071144518f9f95d51ce2e04106ad0acdf661` | https://github.com/saphyr-rs/saphyr |
| eemeli/yaml (npm `yaml`) | `2.9.1` | `sha512-3NxN8+78OdzbT7C/WjGsyfPAtJaN3FNDsWxv7Y7mcDsT/oOmgW8BpyQQFFBnvZE3j9Y2Sdz1ULFLezL7Eb2yFw==` | https://registry.npmjs.org/yaml/-/yaml-2.9.1.tgz |
| snakeyaml-engine | `3.2` | `88d816316a19c6e7c48b04dc7374522ad436fa51ab105407e95b991f86d21167` | https://repo1.maven.org/maven2/org/snakeyaml/snakeyaml-engine/ |
| libyaml | `0.2.5` | `2c891fc7a770e8ba2fec34fc6b545c672beb37e6` | https://github.com/yaml/libyaml |
| js-yaml (npm) | `5.6.1` | `sha512-4JvNA7WykflevZVCbqF7eXF6rlAf6MJnjaHtglP4ZL5IILblKtqDvlrQPoGZ9UayRXn+C8SRMCMj7YV7YJlPrw==` | https://registry.npmjs.org/js-yaml/-/js-yaml-5.6.1.tgz |
| argparse (npm), which js-yaml needs | `3.0.5` | `sha512-U1dXhyJkpza1NJXMyVfCTWtELao3TFxb8BW060AdsHFNCOtfRxPCCB9vQTthvAJJv7WdSX1wFBc6r4/y/zeiyw==` | https://registry.npmjs.org/argparse/-/argparse-3.0.5.tgz |

## HTML reference parsers

What HTML's tokenizer and tree builder are compared with (`formats/html/fuzz/`), fetched and built by
`scripts/fetch-html-refs.sh` into `formats/html/fuzz/build/` (not committed). Git checks lexbor and validator.nu
against the commits. Cargo and npm check the others against the lock files in
`formats/html/fuzz/refs/`.

| Item | Version | Commit or checksum | Source |
|---|---|---|---|
| lexbor | `master` when pinned | `3a79abc17bacc2a4cec2cfa86caae8327b9d0865` | https://github.com/lexbor/lexbor |
| html5ever | `main` when pinned | `1d731576b0b72ebdfc7a9a29cbf0562a24673e60` | https://github.com/servo/html5ever |
| validator.nu's parser | `master` when pinned | `48e9ea2532ffeb2ef3f1a7f39fe8d4a92340b453` | https://github.com/validator/htmlparser |
| parse5 (npm) | `8.1.1` | `sha512-EcR/6WDcU7b2N3vQSxKALCk9lXGtUMQxXio008OEMBE0kavu/7JLfBEeFPzi43nMqVDSbEn3QCK+BMCc9zO//w==` | https://registry.npmjs.org/parse5/-/parse5-8.1.1.tgz |
| entities (npm), which parse5 needs | `9.0.0` | `sha512-oJFNDJg3kTPwAD1cNn2+WmUq4wFoo09npc3Ydf1D7ED4smRiWrsKnaLxykrTWgyGEcusc87P5dxlAleol9kpkg==` | https://registry.npmjs.org/entities/-/entities-9.0.0.tgz |

## CBOR reference parsers

What CBOR's spec is compared with (`formats/cbor/fuzz/`), fetched and built by `scripts/fetch-cbor-refs.sh` into
`formats/cbor/fuzz/build/` (not committed). Git checks EverCBOR against the commit, Cargo and Go check Vest, ciborium
and fxamacker/cbor against the `Cargo.lock` and `go.sum` in `formats/cbor/fuzz/refs/`, and pip checks cbor2.

| Item | Version | Commit or checksum | Source |
|---|---|---|---|
| Vest (crate `vest_lib`) | `0.2.4` | `77ae65527f8b709ca27f4a2c6e5779902be187255ee0749c0d36fe86fb5f14d0` | https://crates.io/crates/vest_lib |
| EverCBOR, in EverParse | `master` when pinned | `8182c92886b412254384253abd3841022df7ef92` | https://github.com/project-everest/everparse |
| ciborium | `0.2.2` | `42e69ffd6f0917f5c029256a24d0161db17cea3997d185db0d35926308770f0e` | https://crates.io/crates/ciborium |
| fxamacker/cbor | `v2.10.0` | `h1:HVF3T5vYwLqO81ebPirWEPNv2SMrUMD3HLnKgEr6uWE=` | https://github.com/fxamacker/cbor |
| cbor2, wheel for CPython 3.13 on x86_64 Linux | `6.4.0` | `86c3736becd312964da45702a13690677e0eae0a1f5422c7a358a564461abe74` | https://pypi.org/project/cbor2/6.4.0/ |
| cbor2, source | `6.4.0` | `40201870aff8f1e75cff17d5ea28c3aad48bc2c593ccbb1efb2870d7951af919` | https://pypi.org/project/cbor2/6.4.0/ |

## lxml demo

Built from source by `scripts/lxml-demo.sh` (decision 0024, item 6) under `target/lxml-demo/`,
against the libxml2 above built as a shared library. lxml is built from its sdist, whose
generated C needs no Cython. Results in `formats/xml/docs/lxml.md`.

| Item | Version | Source | SHA-256 |
|---|---|---|---|
| lxml | `6.2.1` | https://files.pythonhosted.org/packages/source/l/lxml/lxml-6.2.1.tar.gz | `6cb01e7459e7a99d0e446ef323ec4e2c50549407d606756d1ed5f3e0dc82b8c6` |
| libxslt | `1.1.45` | https://download.gnome.org/sources/libxslt/1.1/libxslt-1.1.45.tar.xz | `9acfe68419c4d06a45c550321b3212762d92f41465062ca4ea19e632ee5d216e` |
| setuptools (to build lxml; installed by `.github/workflows/lxml.yml`) | `84.2.1` | https://files.pythonhosted.org/packages/py3/s/setuptools/setuptools-84.2.1-py3-none-any.whl | `ca140b45d5325a9478f880e351484f62fef15f336462e449ca0c03c873d589c2` |
| Python | `3.13` | the interpreter the script runs lxml's tests with (`$PYTHON`, default `python3`) | n/a |

## CI tooling

GitHub Actions are pinned to full commit SHAs.

| Item | Version | Commit / SHA-256 |
|---|---|---|
| `actions/checkout` | `v7.0.1` | `3d3c42e5aac5ba805825da76410c181273ba90b1` |
| `actions/cache` | `v6.1.0` | `55cc8345863c7cc4c66a329aec7e433d2d1c52a9` |
| `actions/setup-python` | `v7.1.0` | `6d4fd22b20465ccc0f7354476588e8df7c9ca0e0` |
| `actions/upload-artifact` | `v7.0.2` | `cf430e030ddbb5b0abf93d22962f4752f3646cd9` |
| `actions/download-artifact` | `v8.0.2` | `9000827ccba6bdab643e8b6fd33ac0654aef8333` |
| `actions/attest` | `v4.2.2` | `1e69f48acb82d1966a394da916b4c1698aa569d6` |
| `actions/deploy-pages` | `v5.0.1` | `368f82528645a54fb793d4d04e342629a3f51346` |
| markdown-it-py (for `scripts/ledger_page.py`; installed by `.github/workflows/ledger.yml`) | `4.4.0` | `54aabf22be5c222fb6267aa11bed4c616658c7cee1ba0dc9bd87a1e3258395ad` |
| mdurl (markdown-it-py needs it) | `0.1.2` | `84008a41e51615a49fc9966191ff91509e3c40b939176e643fd50a5c2196b8f8` |
| Bricsen, the registry whose checker `scripts/check-block.sh` runs on a release's `block.yaml` (its `requirements.txt` pins the Python packages) | `main`, 2026-12-31 | `b3ef262aeb2145af85c4df02ab292544f9ed8574` |
| `Swatinem/rust-cache` | `v2.9.3` | `d1527c8f67ef9af357290475d4af4b0fab8f12e0` |
| `google/clusterfuzzlite` actions (`build_fuzzers`, `run_fuzzers`) | `v1` | `884713a6c30a92e5e8544c39945cd7cb630abcd1` |
| ClusterFuzzLite build image (`.clusterfuzzlite/Dockerfile`) | `gcr.io/oss-fuzz-base/base-builder-rust` | `sha256:541705229a909aa61d989856bd20f69229b593ab1d8cf298dddb02e1f7a8ba13` |
| agent-ready (readiness grader) | `0.1.0` | `39aa15ed33ba028d31f200dfea65f2df444b55f57e6589ed6b0d0badac520a6e` (`agent-ready-0.1.0.tgz`) |
