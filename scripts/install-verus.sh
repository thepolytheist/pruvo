#!/usr/bin/env bash
# Install the Verus release pinned in PINS.md into ./.verus and verify its checksum.
# Usage: scripts/install-verus.sh   then   export PATH="$PWD/.verus/verus-x86-linux:$PATH"
set -euo pipefail

VERUS_VERSION=0.2026.11.27.bfffda9
VERUS_SHA256=0ad50c28ce0bc032b327f52e4df199395761cd907569a7eaa7ec967521e0e7ab

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$root/.verus"
bin="$dest/verus-x86-linux"

if [[ "$(uname -s)-$(uname -m)" != "Linux-x86_64" ]]; then
  echo "install-verus.sh only supports x86_64 Linux; see https://github.com/verus-lang/verus/releases" >&2
  exit 1
fi

if [[ -x "$bin/verus" ]] && grep -q "\"$VERUS_VERSION\"" "$bin/version.json" 2>/dev/null; then
  echo "Verus $VERUS_VERSION already installed in $bin"
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
curl -fsSLo "$tmp/verus.zip" \
  "https://github.com/verus-lang/verus/releases/download/release%2Frolling%2F$VERUS_VERSION/verus-$VERUS_VERSION-x86-linux.zip"
echo "$VERUS_SHA256  $tmp/verus.zip" | sha256sum -c -
rm -rf "$dest"
mkdir -p "$dest"
unzip -q "$tmp/verus.zip" -d "$dest"
echo "Installed Verus $VERUS_VERSION in $bin"
