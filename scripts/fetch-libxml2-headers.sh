#!/usr/bin/env bash
# Fetch the libxml2 release pinned in PINS.md, verify its checksum, configure it (which writes
# include/libxml/xmlversion.h) and keep only its public headers in ./ffi/libxml2/include. The
# FFI shim's layout test (ffi/tests/layout.rs, decision 0023) compiles against them. Not
# committed; fetched on demand. Needs curl, xz and a C compiler.
set -euo pipefail

LIBXML2_VERSION=2.15.4
LIBXML2_SHA256=98087fd181d9070724f3fbc65c7377db03038eb92bd882374daff44940138821

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/ffi/libxml2"

if [[ -f "$dest/.pinned-$LIBXML2_VERSION" ]]; then
  echo "libxml2 $LIBXML2_VERSION headers already in $dest"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
curl -fsSLo "$tmp/libxml2.tar.xz" \
  "https://download.gnome.org/sources/libxml2/${LIBXML2_VERSION%.*}/libxml2-$LIBXML2_VERSION.tar.xz"
echo "$LIBXML2_SHA256  $tmp/libxml2.tar.xz" | sha256sum -c -
mkdir "$tmp/src"
tar xJf "$tmp/libxml2.tar.xz" -C "$tmp/src" --strip-components=1
# The same configuration as oracle/docker/libxml2, so the headers match the reference parser.
(cd "$tmp/src" && ./configure --without-python --without-zlib --without-lzma >/dev/null)
rm -rf "$dest"
mkdir -p "$dest/include"
cp -r "$tmp/src/include/libxml" "$dest/include/"
rm -f "$dest/include/libxml/"*.in "$dest/include/libxml/Makefile"* "$dest/include/libxml/meson.build"
touch "$dest/.pinned-$LIBXML2_VERSION"
echo "Fetched libxml2 $LIBXML2_VERSION headers into $dest"
