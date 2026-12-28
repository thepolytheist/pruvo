#!/usr/bin/env bash
# Fetch the W3C XML Conformance Test Suite pinned in PINS.md into formats/xml/oracle/xmlts
# and verify its checksum. The suite is not committed; it is fetched on demand.
set -euo pipefail

XMLTS_VERSION=20130923
XMLTS_SHA256=9b61db9f5dbffa545f4b8d78422167083a8568c59bd1129f94138f936cf6fc1f

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/formats/xml/oracle/xmlts"

if [[ -f "$dest/.pinned-$XMLTS_VERSION" ]]; then
  echo "W3C XML test suite $XMLTS_VERSION already in $dest"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
curl -fsSLo "$tmp/xmlts.tar.gz" "https://www.w3.org/XML/Test/xmlts$XMLTS_VERSION.tar.gz"
echo "$XMLTS_SHA256  $tmp/xmlts.tar.gz" | sha256sum -c -
rm -rf "$dest"
mkdir -p "$dest"
tar xzf "$tmp/xmlts.tar.gz" -C "$dest" --strip-components=1
touch "$dest/.pinned-$XMLTS_VERSION"
echo "Fetched W3C XML test suite $XMLTS_VERSION into $dest"
