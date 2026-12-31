#!/usr/bin/env bash
# Fetch the tree construction tests of the Web Platform Tests at the commit pinned in PINS.md into
# ./formats/html/wpt. Git checks the files against the commit. The tests are not committed; they are
# fetched on demand. Only these files are downloaded, not the whole repository.
set -euo pipefail

WPT_COMMIT=78a1eea8e20fdf58c2ab1064f68964bd1837fefb
WPT_DIR=html/syntax/parsing/resources

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/formats/html/wpt"

if [[ -f "$dest/.pinned-$WPT_COMMIT" ]]; then
  echo "Web Platform Tests $WPT_COMMIT already in $dest"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp"
git -C "$tmp" remote add origin https://github.com/web-platform-tests/wpt.git
git -C "$tmp" fetch -q --depth 1 --filter=tree:0 origin "$WPT_COMMIT"
test "$(git -C "$tmp" rev-parse FETCH_HEAD)" = "$WPT_COMMIT"
git -C "$tmp" checkout -q FETCH_HEAD -- "$WPT_DIR" LICENSE.md
rm -rf "$dest"
mkdir -p "$dest"
cp "$tmp/$WPT_DIR"/*.dat "$tmp/LICENSE.md" "$dest/"
touch "$dest/.pinned-$WPT_COMMIT"
echo "Fetched Web Platform Tests $WPT_COMMIT into $dest"
