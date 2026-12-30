#!/usr/bin/env bash
# Fetch html5lib-tests at the commit pinned in PINS.md into ./formats/html/html5lib-tests. Git checks
# the files against the commit. The suite is not committed; it is fetched on demand.
set -euo pipefail

HTML5LIBTESTS_COMMIT=c5495c539ca8a79c3c5107f5f14010bcff9a35d5

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/formats/html/html5lib-tests"

if [[ -f "$dest/.pinned-$HTML5LIBTESTS_COMMIT" ]]; then
  echo "html5lib-tests $HTML5LIBTESTS_COMMIT already in $dest"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp"
git -C "$tmp" fetch -q --depth 1 https://github.com/html5lib/html5lib-tests.git "$HTML5LIBTESTS_COMMIT"
git -C "$tmp" -c advice.detachedHead=false checkout -q FETCH_HEAD
test "$(git -C "$tmp" rev-parse HEAD)" = "$HTML5LIBTESTS_COMMIT"
rm -rf "$dest"
mkdir -p "$dest"
cp -R "$tmp/tokenizer" "$tmp/LICENSE" "$dest/"
touch "$dest/.pinned-$HTML5LIBTESTS_COMMIT"
echo "Fetched html5lib-tests $HTML5LIBTESTS_COMMIT into $dest"
