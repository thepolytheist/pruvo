#!/usr/bin/env bash
# Fetch JSONTestSuite at the commit pinned in PINS.md into ./formats/json/JSONTestSuite. Git checks
# the files against the commit. The suite is not committed; it is fetched on demand.
set -euo pipefail

JSONTESTSUITE_COMMIT=1ef36fa01286573e846ac449e8683f8833c5b26a

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/formats/json/JSONTestSuite"

if [[ -f "$dest/.pinned-$JSONTESTSUITE_COMMIT" ]]; then
  echo "JSONTestSuite $JSONTESTSUITE_COMMIT already in $dest"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp"
git -C "$tmp" fetch -q --depth 1 https://github.com/nst/JSONTestSuite.git "$JSONTESTSUITE_COMMIT"
git -C "$tmp" -c advice.detachedHead=false checkout -q FETCH_HEAD
test "$(git -C "$tmp" rev-parse HEAD)" = "$JSONTESTSUITE_COMMIT"
rm -rf "$dest"
mkdir -p "$dest"
cp -R "$tmp/test_parsing" "$tmp/LICENSE" "$dest/"
touch "$dest/.pinned-$JSONTESTSUITE_COMMIT"
echo "Fetched JSONTestSuite $JSONTESTSUITE_COMMIT into $dest"
