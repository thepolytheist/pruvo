#!/usr/bin/env bash
# The lxml demo of decision 0024, item 6: build the pinned libxml2 as a shared library, libxslt and
# lxml from its sdist against them, then run lxml's own test suite twice, once plainly (the
# baseline) and once with libpruvo_preload preloaded, and write the comparison to docs/lxml.md
# (scripts/lxml_report.py, with the triage in docs/lxml-triage.tsv).
#
# Linux only (LD_PRELOAD). Needs curl, xz, make, a C compiler, cargo and the pinned Python with
# setuptools. The sdist's generated C means no Cython is needed. Everything is built under
# target/lxml-demo (or $PRUVO_LXML_WORK); nothing is installed system-wide.
#
#   scripts/lxml-demo.sh            build what is missing, run both suites, write docs/lxml.md
#   scripts/lxml-demo.sh --build    build only
set -euo pipefail

# libxml2's version and checksum are the FFI tests' pin, read from the script that fetches it.
root="$(cd "$(dirname "$0")/.." && pwd)"
eval "$(grep -E '^LIBXML2_(VERSION|SHA256)=' "$root/scripts/fetch-libxml2.sh")"
LIBXSLT_VERSION=1.1.45
LIBXSLT_SHA256=9acfe68419c4d06a45c550321b3212762d92f41465062ca4ea19e632ee5d216e
LXML_VERSION=6.2.1
LXML_SHA256=6cb01e7459e7a99d0e446ef323ec4e2c50549407d606756d1ed5f3e0dc82b8c6
PYTHON_VERSION=3.13

if [[ "$(uname -s)" != Linux ]]; then
  echo "the lxml demo needs Linux (LD_PRELOAD)" >&2
  exit 1
fi
python="${PYTHON:-python3}"
have="$("$python" -c 'import sys; print("%d.%d" % sys.version_info[:2])')"
if [[ "$have" != "$PYTHON_VERSION" ]]; then
  echo "the lxml demo is pinned to Python $PYTHON_VERSION; $python is $have" >&2
  exit 1
fi

work="${PRUVO_LXML_WORK:-$root/target/lxml-demo}"
prefix="$work/prefix"
mkdir -p "$work"

# fetch URL SHA256 FILE: download once, check the pin every time.
fetch() {
  if [[ ! -f "$3" ]]; then
    curl -fsSLo "$3.part" "$1"
    mv "$3.part" "$3"
  fi
  echo "$2  $3" | sha256sum -c --quiet -
}

# unpack ARCHIVE DIR: a fresh tree, so a build never sees an earlier one's leftovers.
unpack() {
  rm -rf "$2"
  mkdir -p "$2"
  tar xf "$1" -C "$2" --strip-components=1
}

if [[ ! -f "$prefix/.built-libxml2-$LIBXML2_VERSION" ]]; then
  fetch "https://download.gnome.org/sources/libxml2/${LIBXML2_VERSION%.*}/libxml2-$LIBXML2_VERSION.tar.xz" \
    "$LIBXML2_SHA256" "$work/libxml2-$LIBXML2_VERSION.tar.xz"
  unpack "$work/libxml2-$LIBXML2_VERSION.tar.xz" "$work/libxml2"
  # The configuration of scripts/fetch-libxml2.sh and oracle/docker/libxml2.
  (cd "$work/libxml2" && ./configure --prefix="$prefix" --without-python --without-zlib \
    --without-lzma >/dev/null && make -j"$(nproc)" >/dev/null && make install >/dev/null)
  touch "$prefix/.built-libxml2-$LIBXML2_VERSION"
fi

if [[ ! -f "$prefix/.built-libxslt-$LIBXSLT_VERSION" ]]; then
  fetch "https://download.gnome.org/sources/libxslt/${LIBXSLT_VERSION%.*}/libxslt-$LIBXSLT_VERSION.tar.xz" \
    "$LIBXSLT_SHA256" "$work/libxslt-$LIBXSLT_VERSION.tar.xz"
  unpack "$work/libxslt-$LIBXSLT_VERSION.tar.xz" "$work/libxslt"
  (cd "$work/libxslt" && PKG_CONFIG_PATH="$prefix/lib/pkgconfig" ./configure --prefix="$prefix" \
    --with-libxml-prefix="$prefix" --without-python --without-crypto >/dev/null \
    && make -j"$(nproc)" >/dev/null && make install >/dev/null)
  touch "$prefix/.built-libxslt-$LIBXSLT_VERSION"
fi

lxml="$work/lxml"
if [[ ! -f "$lxml/.built-$LXML_VERSION" ]]; then
  fetch "https://files.pythonhosted.org/packages/source/l/lxml/lxml-$LXML_VERSION.tar.gz" \
    "$LXML_SHA256" "$work/lxml-$LXML_VERSION.tar.gz"
  unpack "$work/lxml-$LXML_VERSION.tar.gz" "$lxml"
  # In place, linked to the libraries above by their run path, so the tests import this build.
  (cd "$lxml" && LDFLAGS="-Wl,-rpath,$prefix/lib" "$python" setup.py build_ext -i \
    --with-xml2-config="$prefix/bin/xml2-config" --with-xslt-config="$prefix/bin/xslt-config" \
    >"$work/lxml-build.log" 2>&1) || { tail -30 "$work/lxml-build.log" >&2; exit 1; }
  touch "$lxml/.built-$LXML_VERSION"
fi

# The library lxml loads must be the pinned one, or the comparison says nothing.
etree="$(ls "$lxml"/src/lxml/etree*.so)"
if ! ldd "$etree" | grep -q "$prefix/lib/libxml2.so"; then
  echo "$etree does not load $prefix/lib/libxml2.so" >&2
  exit 1
fi

(cd "$root" && cargo build -q --release -p pruvo-preload)
preload="$root/target/release/libpruvo_preload.so"

[[ "${1:-}" == --build ]] && exit 0

# test.py exits non-zero when any test fails, in either run; the report is what counts.
(cd "$lxml" && "$python" test.py -vv) >"$work/baseline.log" 2>&1 || true
(cd "$lxml" && LD_PRELOAD="$preload" "$python" test.py -vv) >"$work/preload.log" 2>&1 || true

"$python" -I "$root/scripts/lxml_report.py" \
  --baseline "$work/baseline.log" --preload "$work/preload.log" \
  --triage "$root/docs/lxml-triage.tsv" --out "$root/docs/lxml.md" \
  --versions "libxml2 $LIBXML2_VERSION, libxslt $LIBXSLT_VERSION, lxml $LXML_VERSION, Python $have"
