#!/usr/bin/env bash
# Check a Bricsen manifest (scripts/block.py) with the registry's own checker, at the commit pinned in PINS.md.
# Needs Python with venv, and network access. Usage: scripts/check-block.sh path/to/block.yaml
set -euo pipefail

BRICSEN_COMMIT=776fe670a790105153a5b8fc7591b4aca14894c3

block="$(realpath "$1")"
# Bricsen keeps a manifest at index/<name>/<version>/, and checks that the two agree with it.
name="$(sed -n '/^block:/,/^[^ ]/s/^  name: "\(.*\)"$/\1/p' "$block")"
version="$(sed -n '/^block:/,/^[^ ]/s/^  version: "\(.*\)"$/\1/p' "$block")"
if [[ ! "$name" =~ ^[a-z0-9-]+$ || ! "$version" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
  echo "$1 names no block and version" >&2
  exit 1
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp/bricsen"
git -C "$tmp/bricsen" fetch -q --depth 1 https://github.com/bricsen/bricsen.git "$BRICSEN_COMMIT"
git -C "$tmp/bricsen" -c advice.detachedHead=false checkout -q FETCH_HEAD
test "$(git -C "$tmp/bricsen" rev-parse HEAD)" = "$BRICSEN_COMMIT"
python3 -m venv "$tmp/venv"
"$tmp/venv/bin/pip" install -q --disable-pip-version-check -r "$tmp/bricsen/requirements.txt"
mkdir -p "$tmp/bricsen/index/$name/$version"
cp "$block" "$tmp/bricsen/index/$name/$version/block.yaml"
"$tmp/venv/bin/python" "$tmp/bricsen/scripts/validate.py"
echo "$name $version is a valid Bricsen manifest"
