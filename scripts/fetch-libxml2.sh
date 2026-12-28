#!/usr/bin/env bash
# Fetch the libxml2 release pinned in PINS.md, verify its checksum, build it, and keep its public
# headers in formats/xml/ffi/libxml2/include, its shared library in formats/xml/ffi/libxml2/lib and its xmllint in
# formats/xml/ffi/libxml2/bin (run with LD_LIBRARY_PATH=formats/xml/ffi/libxml2/lib). The FFI shim's
# tests compile against the headers (formats/xml/ffi/tests/layout.rs, decision 0023) and compare C programs
# run against the library and against the shim (formats/xml/ffi/tests/c_abi.rs). Not committed; fetched on
# demand. pruvo-xmllint's output is compared with this xmllint's (formats/xml/cli/tests/xmllint.rs, decision
# 0025). Needs curl, xz, make and a C compiler.
set -euo pipefail

LIBXML2_VERSION=2.15.4
LIBXML2_SHA256=98087fd181d9070724f3fbc65c7377db03038eb92bd882374daff44940138821

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/formats/xml/ffi/libxml2"

# The marker is written last, after the build; the headers-only installer's `.pinned-*` marker does
# not count.
if [[ -f "$dest/.built-$LIBXML2_VERSION" && -f "$dest/lib/libxml2.so" && -x "$dest/bin/xmllint" ]]; then
  echo "libxml2 $LIBXML2_VERSION already in $dest"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
curl -fsSLo "$tmp/libxml2.tar.xz" \
  "https://download.gnome.org/sources/libxml2/${LIBXML2_VERSION%.*}/libxml2-$LIBXML2_VERSION.tar.xz"
echo "$LIBXML2_SHA256  $tmp/libxml2.tar.xz" | sha256sum -c -
mkdir "$tmp/src"
tar xJf "$tmp/libxml2.tar.xz" -C "$tmp/src" --strip-components=1
# The same configuration as formats/xml/oracle/docker/libxml2, so the library is the reference parser.
(cd "$tmp/src" && ./configure --without-python --without-zlib --without-lzma >/dev/null \
  && make -j"$(nproc)" >/dev/null)
rm -rf "$dest"
mkdir -p "$dest/include"
cp -r "$tmp/src/include/libxml" "$dest/include/"
rm -f "$dest/include/libxml/"*.in "$dest/include/libxml/Makefile"* "$dest/include/libxml/meson.build"
mkdir "$dest/lib"
cp -P "$tmp/src/.libs/"libxml2.so* "$dest/lib/"
mkdir "$dest/bin"
cp "$tmp/src/.libs/xmllint" "$dest/bin/"
touch "$dest/.built-$LIBXML2_VERSION"
echo "Fetched and built libxml2 $LIBXML2_VERSION into $dest"
