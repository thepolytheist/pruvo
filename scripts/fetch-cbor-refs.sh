#!/usr/bin/env bash
# Fetch the CBOR reference parsers pinned in PINS.md (Vest, EverCBOR, ciborium, fxamacker/cbor and
# cbor2), and build their drivers (formats/cbor/fuzz/refs/) into ./formats/cbor/fuzz/build. Git checks
# EverCBOR against the commit, Cargo and Go check Vest, ciborium and fxamacker/cbor against Cargo.lock and
# go.sum, and pip checks cbor2 against the hashes here: its wheel for CPython 3.13 on x86_64 Linux, or its
# source, which pip then builds (that needs Rust). Not committed; fetched on demand. Needs git, a C
# compiler, Cargo, Go, and Python with pip.
set -euo pipefail

EVERPARSE_COMMIT=8182c92886b412254384253abd3841022df7ef92
CBOR2_VERSION=6.4.0
CBOR2_WHEEL_SHA256=86c3736becd312964da45702a13690677e0eae0a1f5422c7a358a564461abe74
CBOR2_SOURCE_SHA256=40201870aff8f1e75cff17d5ea28c3aad48bc2c593ccbb1efb2870d7951af919

root="$(cd "$(dirname "$0")/.." && pwd)"
refs="$root/formats/cbor/fuzz/refs"
dest="$root/formats/cbor/fuzz/build"
mkdir -p "$dest"

# EverParse is large, and EverCBOR's C code is a few files of it.
src="$dest/everparse"
if [[ ! -f "$src/.pinned-$EVERPARSE_COMMIT" ]]; then
  rm -rf "$src"
  git init -q "$src"
  git -C "$src" remote add origin https://github.com/project-everest/everparse.git
  git -C "$src" sparse-checkout set --no-cone /include/everparse/ /src/cbor/pulse/det/c/ /src/cbor/pulse/nondet/c/
  git -C "$src" fetch -q --depth 1 --filter=blob:none origin "$EVERPARSE_COMMIT"
  git -C "$src" -c advice.detachedHead=false checkout -q FETCH_HEAD
  test "$(git -C "$src" rev-parse HEAD)" = "$EVERPARSE_COMMIT"
  touch "$src/.pinned-$EVERPARSE_COMMIT"
fi
evercbor() { # the driver, EverCBOR's source, the driver's options
  local out="$dest/$1" code="$2"
  shift 2
  "${CC:-cc}" -O2 -Wall -Werror "$@" -isystem "$src/include" -c -o "$out.o" "$refs/evercbor.c"
  "${CC:-cc}" -O2 -I "$src/include" -I "$src/include/everparse" -o "$out" "$out.o" "$src/src/cbor/pulse/$code"
}
evercbor ref-evercbor nondet/c/CBORNondet.c
evercbor ref-evercbor-det det/c/CBORDet.c -DDET

cargo build -q --release --locked --manifest-path "$refs/rust/Cargo.toml" --target-dir "$dest/rust"
cp "$dest/rust/release/ref-cbor" "$dest/ref-rust"
(cd "$refs/fxamacker" && go build -mod=readonly -o "$dest/ref-fxamacker" .)

if [[ ! -f "$dest/cbor2/.pinned-$CBOR2_SOURCE_SHA256" ]]; then
  rm -rf "$dest/cbor2"
  echo "cbor2==$CBOR2_VERSION --hash=sha256:$CBOR2_WHEEL_SHA256 --hash=sha256:$CBOR2_SOURCE_SHA256" >"$dest/cbor2.txt"
  "${PYTHON:-python3}" -m pip install -q --disable-pip-version-check --no-deps --require-hashes \
    --target "$dest/cbor2" -r "$dest/cbor2.txt"
  touch "$dest/cbor2/.pinned-$CBOR2_SOURCE_SHA256"
fi
echo "Built the CBOR reference drivers in $dest"
