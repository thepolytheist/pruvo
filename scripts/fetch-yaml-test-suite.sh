#!/usr/bin/env bash
# Fetch the YAML test suite at the commit of its data branch pinned in PINS.md into
# ./formats/yaml/yaml-test-suite. Git checks the files against the commit. The suite is not
# committed; it is fetched on demand.
set -euo pipefail

YAMLTESTSUITE_COMMIT=6ad3d2c62885d82fc349026c136ef560838fdf3d

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/formats/yaml/yaml-test-suite"

if [[ -f "$dest/.pinned-$YAMLTESTSUITE_COMMIT" ]]; then
  echo "yaml-test-suite $YAMLTESTSUITE_COMMIT already in $dest"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp"
git -C "$tmp" fetch -q --depth 1 https://github.com/yaml/yaml-test-suite.git "$YAMLTESTSUITE_COMMIT"
git -C "$tmp" -c advice.detachedHead=false checkout -q FETCH_HEAD
test "$(git -C "$tmp" rev-parse HEAD)" = "$YAMLTESTSUITE_COMMIT"
rm -rf "$tmp/.git" "$dest"
mkdir -p "$dest"
cp -R "$tmp/." "$dest/"
touch "$dest/.pinned-$YAMLTESTSUITE_COMMIT"
echo "Fetched yaml-test-suite $YAMLTESTSUITE_COMMIT into $dest"
