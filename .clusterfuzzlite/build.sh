#!/bin/bash -eu
# ClusterFuzzLite build (plan §7 step 6): the libFuzzer targets `capi` and `preload` of
# formats/xml/fuzz/mutation, the C entry points of the FFI shim (decision 0023) and of the preload library
# (decision 0024), the trusted `unsafe` code the proofs do not reach, with their seed corpora and
# dictionary. `preload` links the pinned libxml2 the image built, copied next to it. The `bytes` target is left out: some inputs take seconds on the spec checker's slow
# paths (formats/xml/fuzz/README.md, "Known limits"), which ClusterFuzzLite would report as timeouts. The
# builder image's own nightly is older than the one this repository pins
# (formats/xml/fuzz/mutation/rust-toolchain.toml, PINS.md), so that one is installed and used instead.
cd "$SRC/pruvo/formats/xml/fuzz/mutation"
TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust-toolchain.toml)
rustup toolchain install "$TOOLCHAIN" --profile minimal
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"

export PRUVO_LIBXML2_LIB="$SRC/libxml2/lib"
for t in capi preload; do
  cargo fuzz build --fuzz-dir . -O "$t"
  cp "target/x86_64-unknown-linux-gnu/release/$t" "$OUT/"
  cp xml.dict "$OUT/$t.dict"
done
cp -P "$PRUVO_LIBXML2_LIB"/libxml2.so* "$OUT/"

# Seed corpora: the W3C suite's documents up to 4 KiB outside XML 1.1. For `capi`, each behind an
# options byte: 0x06 is NOENT|NOCDATA; 0x0f adds DTDATTR and NOERROR. For `preload`, behind a
# byte for how it is read and one for options and encoding: from memory, through IO, pushed 4 bytes
# at a time, pushed 9 bytes at a time with DTDATTR and as ISO-8859-1.
python3 - "$SRC/xmlts" "$OUT" <<'PY'
import os, sys, zipfile
suite, out = sys.argv[1], sys.argv[2]
docs = []
for d, dirs, files in os.walk(suite):
    dirs[:] = sorted(x for x in dirs if x != "xml-1.1")
    for f in sorted(files):
        p = os.path.join(d, f)
        if f.endswith(".xml") and os.path.getsize(p) <= 4096:
            docs.append(open(p, "rb").read())
prefixes = {
    "capi": [bytes([0x06]), bytes([0x0F])],
    "preload": [bytes([0x00, 0x06]), bytes([0x02, 0x07]), bytes([0x0F, 0x06]), bytes([0x23, 0x86])],
}
for target, pre in prefixes.items():
    with zipfile.ZipFile(os.path.join(out, f"{target}_seed_corpus.zip"), "w") as z:
        for n, b in enumerate(docs):
            for p in pre:
                z.writestr(f"w3c-{n}-{p.hex()}", p + b)
print(len(docs), "seed documents")
PY
