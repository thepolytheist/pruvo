#!/usr/bin/env bash
# Install the Verus release pinned in PINS.md into ./.verus and verify its checksum.
# It comes from this repository's releases: upstream no longer serves the pinned one (PINS.md).
# Usage: scripts/install-verus.sh   then   export PATH="$PWD/.verus/verus-x86-linux:$PATH"
set -euo pipefail

VERUS_VERSION=0.2026.11.27.bfffda9
VERUS_SHA256=ecb3f50d1324d0beb00cb7b05d79f67e9993f7f1e7ca9fdd685f0d9382320bf4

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
curl -fsSLo "$tmp/verus.tar.gz" \
  "https://github.com/thepolytheist/pruvo/releases/download/verus-$VERUS_VERSION/verus-$VERUS_VERSION-x86-linux.tar.gz"
echo "$VERUS_SHA256  $tmp/verus.tar.gz" | sha256sum -c -
rm -rf "$dest"
mkdir -p "$dest"
tar -xzf "$tmp/verus.tar.gz" -C "$dest"
echo "Installed Verus $VERUS_VERSION in $bin"
