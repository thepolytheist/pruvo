#!/usr/bin/env bash
# Grade this repository with agent-ready (the version pinned in PINS.md) and fail unless
# the score is a perfect 100. Usage: scripts/agent-ready.sh
set -euo pipefail

AGENT_READY_VERSION=0.1.0
AGENT_READY_SHA256=39aa15ed33ba028d31f200dfea65f2df444b55f57e6589ed6b0d0badac520a6e

root="$(cd "$(dirname "$0")/.." && pwd)"
tool="$root/target/agent-ready-$AGENT_READY_VERSION"

if [[ ! -x "$tool/node_modules/.bin/agent-ready" ]]; then
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' EXIT
  curl -fsSLo "$tmp/agent-ready.tgz" \
    "https://github.com/thepolytheist/agent-ready/releases/download/v$AGENT_READY_VERSION/agent-ready-$AGENT_READY_VERSION.tgz"
  echo "$AGENT_READY_SHA256  $tmp/agent-ready.tgz" | sha256sum -c -
  mkdir -p "$tool"
  npm install --silent --no-audit --no-fund --prefix "$tool" "$tmp/agent-ready.tgz"
fi

"$tool/node_modules/.bin/agent-ready" "$root"
score="$("$tool/node_modules/.bin/agent-ready" "$root" --json | node -e \
  'let s="";process.stdin.on("data",d=>s+=d).on("end",()=>console.log(JSON.parse(s).score))')"
if [[ "$score" != "100" ]]; then
  echo "agent-ready score is $score/100; this repository requires 100." >&2
  exit 1
fi
echo "agent-ready: 100/100"
