#!/bin/bash -eu
# ClusterFuzzLite build (plan §7 step 6): the libFuzzer target `capi` of fuzz/mutation, the FFI
# shim's C entry points, the trusted `unsafe` code the proofs do not reach, with its seed corpus and
# dictionary. The `bytes` target is left out: some inputs take seconds on the spec checker's slow
# paths (fuzz/README.md, "Known limits"), which ClusterFuzzLite would report as timeouts. The
# builder image's own nightly is older than the one this repository pins
# (fuzz/mutation/rust-toolchain.toml, PINS.md), so that one is installed and used instead.
cd "$SRC/pruvo/fuzz/mutation"
TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust-toolchain.toml)
rustup toolchain install "$TOOLCHAIN" --profile minimal
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"

cargo fuzz build --fuzz-dir . -O capi
cp target/x86_64-unknown-linux-gnu/release/capi "$OUT/"
cp xml.dict "$OUT/capi.dict"

# Seed corpus: the W3C suite's documents up to 4 KiB outside XML 1.1, each behind an options byte:
# 0x06 is NOENT|NOCDATA; 0x0f adds DTDATTR and NOERROR.
python3 - "$SRC/xmlts" "$OUT/capi_seed_corpus.zip" <<'PY'
import os, sys, zipfile
suite, out = sys.argv[1], sys.argv[2]
n = 0
with zipfile.ZipFile(out, "w") as z:
    for d, dirs, files in os.walk(suite):
        dirs[:] = sorted(x for x in dirs if x != "xml-1.1")
        for f in sorted(files):
            p = os.path.join(d, f)
            if f.endswith(".xml") and os.path.getsize(p) <= 4096:
                b = open(p, "rb").read()
                for pick in (0x06, 0x0F):
                    z.writestr(f"w3c-{n}-{pick:02x}", bytes([pick]) + b)
                n += 1
print(n, "seed documents")
PY
