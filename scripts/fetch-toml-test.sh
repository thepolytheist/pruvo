#!/usr/bin/env bash
# Fetch toml-test at the commit pinned in PINS.md into ./formats/toml/toml-test. Git checks
# the files against the commit. The suite is not committed; it is fetched on demand.
set -euo pipefail

TOMLTEST_COMMIT=96fd088448ec0f4d9f061c730ed7854399c46faf

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/formats/toml/toml-test"

if [[ -f "$dest/.pinned-$TOMLTEST_COMMIT" ]]; then
  echo "toml-test $TOMLTEST_COMMIT already in $dest"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp"
git -C "$tmp" fetch -q --depth 1 https://github.com/toml-lang/toml-test.git "$TOMLTEST_COMMIT"
git -C "$tmp" -c advice.detachedHead=false checkout -q FETCH_HEAD
test "$(git -C "$tmp" rev-parse HEAD)" = "$TOMLTEST_COMMIT"
rm -rf "$dest"
mkdir -p "$dest"
cp -R "$tmp/tests" "$tmp/LICENSE" "$dest/"
touch "$dest/.pinned-$TOMLTEST_COMMIT"
echo "Fetched toml-test $TOMLTEST_COMMIT into $dest"
