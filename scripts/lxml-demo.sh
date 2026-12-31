#!/usr/bin/env bash
# The lxml demo of decision 0024, item 6: build the pinned libxml2 as a shared library, libxslt and
# lxml from its sdist against them, then run lxml's own test suite twice, once plainly (the
# baseline) and once with libpruvo_preload preloaded, and write the comparison to formats/xml/docs/lxml.md
# (scripts/lxml_report.py, with the triage in formats/xml/docs/lxml-triage.tsv).
#
# Linux only (LD_PRELOAD). Needs curl, xz, make, a C compiler, cargo and the pinned Python with
# setuptools. The sdist's generated C means no Cython is needed. Everything is built under
# target/lxml-demo (or $PRUVO_LXML_WORK); nothing is installed system-wide.
#
#   scripts/lxml-demo.sh            build what is missing, run both suites, write formats/xml/docs/lxml.md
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
# A path, not a command name, is taken from here: the builds below run in other directories.
if [[ "$python" == */* ]]; then
  python="$(cd "$(dirname "$python")" && pwd)/$(basename "$python")"
fi
have="$("$python" -c 'import sys; print("%d.%d" % sys.version_info[:2])')"
if [[ "$have" != "$PYTHON_VERSION" ]]; then
  echo "the lxml demo is pinned to Python $PYTHON_VERSION; $python is $have" >&2
  exit 1
fi

work="${PRUVO_LXML_WORK:-$root/target/lxml-demo}"
mkdir -p "$work"
work="$(cd "$work" && pwd)"
# One run at a time per work directory: a second would rebuild under the first, or overwrite its
# logs, and the report would then describe neither.
exec 9>"$work/.lock"
if ! flock -n 9; then
  echo "another lxml demo is running in $work" >&2
  exit 1
fi
prefix="$work/prefix"
lxml="$work/lxml"

# What is built here depends on all three pins: a change to any of them, back and forth
# included, starts the libraries and lxml over.
stamp="libxml2 $LIBXML2_VERSION $LIBXML2_SHA256 libxslt $LIBXSLT_VERSION $LIBXSLT_SHA256 lxml $LXML_VERSION $LXML_SHA256 python $PYTHON_VERSION"
if [[ "$(cat "$work/.pins" 2>/dev/null)" != "$stamp" ]]; then
  rm -rf "$prefix" "$lxml" "$work/.pins"
fi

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
  # The configuration of scripts/fetch-libxml2.sh and formats/xml/oracle/docker/libxml2.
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

echo "$stamp" >"$work/.pins"

# The libraries lxml loads must be the pinned ones, or the comparison says nothing.
etree="$(ls "$lxml"/src/lxml/etree*.so)"
if ! ldd "$etree" | grep -q "$prefix/lib/libxml2.so"; then
  echo "$etree does not load $prefix/lib/libxml2.so" >&2
  exit 1
fi
want="$LIBXML2_VERSION $LIBXSLT_VERSION $LXML_VERSION"
got="$(cd "$lxml/src" && env -u LD_PRELOAD "$python" -c '
from lxml import etree
v = lambda t: ".".join(map(str, t))
print(v(etree.LIBXML_VERSION), v(etree.LIBXSLT_VERSION), v(etree.LXML_VERSION[:3]))')"
if [[ "$got" != "$want" ]]; then
  echo "lxml runs with libxml2, libxslt and lxml $got, not the pinned $want" >&2
  exit 1
fi

# The library Cargo built, wherever its target directory is.
preload="$(cd "$root" && cargo build --release -p pruvo-xml-preload --message-format=json-render-diagnostics \
  | "$python" -I -c '
import json, sys
for line in sys.stdin:
    m = json.loads(line)
    if m.get("reason") == "compiler-artifact" and m["target"]["name"] == "pruvo_preload":
        for f in m["filenames"]:
            if f.endswith(".so"):
                print(f)')"
if [[ ! -f "$preload" ]]; then
  echo "cargo built no libpruvo_preload.so" >&2
  exit 1
fi

[[ "${1:-}" == --build ]] && exit 0

# Each run must be the parser it claims to be: the baseline with libxml2's, the other with the
# verified parser's, which names the rule a document breaks. A preload the loader cannot open is
# only a warning, so it is checked here, not assumed.
probe='
from lxml import etree
try:
    etree.XML("<a>")
except etree.XMLSyntaxError as e:
    print("pruvo" if str(e).startswith("pruvo: ") else "libxml2")'
base_parser="$(cd "$lxml/src" && env -u LD_PRELOAD "$python" -c "$probe" 2>&1)"
pre_parser="$(cd "$lxml/src" && LD_PRELOAD="$preload" "$python" -c "$probe" 2>&1)"
if [[ "$base_parser" != libxml2 || "$pre_parser" != pruvo ]]; then
  echo "the runs would not compare libxml2 with the verified parser:" >&2
  echo "  without the preload: $base_parser" >&2
  echo "  with $preload: $pre_parser" >&2
  exit 1
fi

# lxml adds tests when it finds optional packages (BeautifulSoup, cssselect, ...), so -E and -S keep
# out whatever this machine has installed: the same tests run everywhere.
# test.py exits non-zero when any test fails, in either run; the report is what counts.
(cd "$lxml" && env -u LD_PRELOAD "$python" -E -S test.py -vv) >"$work/baseline.log" 2>&1 || true
(cd "$lxml" && LD_PRELOAD="$preload" "$python" -E -S test.py -vv) >"$work/preload.log" 2>&1 || true

"$python" -I "$root/scripts/lxml_report.py" \
  --baseline "$work/baseline.log" --preload "$work/preload.log" \
  --triage "$root/formats/xml/docs/lxml-triage.tsv" --out "$root/formats/xml/docs/lxml.md" \
  --versions "libxml2 $LIBXML2_VERSION, libxslt $LIBXSLT_VERSION, lxml $LXML_VERSION, Python $have"
