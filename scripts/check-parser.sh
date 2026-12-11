#!/usr/bin/env bash
# The crate checks for T1 to T3 (decision 0017, "T1 to T3"; decision 0018, step 1): fail unless
# the code of parser/src, comments aside,
#   1. keeps #![forbid(unsafe_code)] in lib.rs (T1, with Verus's bounds and overflow checks);
#   2. has no assume, admit, external_body, external or assume_specification outside ALLOW below;
#   3. has no exec_allows_no_decreases_clause, so every loop and recursive exec function carries
#      a decreases clause that Verus checks (T3);
#   4. has no unwrap, expect, panic! or unreachable! (T2; indexing and arithmetic are checked by
#      Verus itself).
# The fifth check, cargo verus verify --workspace, is CI's Verus job.
# Usage: scripts/check-parser.sh [dir]   (dir defaults to parser/src)
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
dir="${1:-$root/parser/src}"

# Exceptions to check 2, as "file:pattern" lines. Decision 0017 keeps this list; it is empty.
ALLOW=()

fail=0
report() {
  echo "check-parser: $1" >&2
  fail=1
}

if ! grep -qx '#!\[forbid(unsafe_code)\]' "$dir/lib.rs"; then
  report "$dir/lib.rs: #![forbid(unsafe_code)] is missing (T1)"
fi

# Each check: a description, then an extended regular expression matched outside comments.
checks=(
  "T1/T2 trusted assumption (assume, admit, external_body, external, assume_specification)"
  '\bassume[[:space:]]*\(|\badmit[[:space:]]*\(|verifier::external_body|verifier::external\b|verifier\(external|\bassume_specification\b'
  "T3 loop or recursion without a checked decreases clause"
  'exec_allows_no_decreases_clause'
  "T2 possible panic (unwrap, expect, panic!, unreachable!)"
  '\.unwrap[[:space:]]*\(|\.expect[[:space:]]*\(|\bpanic![[:space:]]*\(|\bunreachable![[:space:]]*\('
)

while IFS= read -r -d '' file; do
  rel="${file#"$root"/}"
  # The code without comments: drop everything from `//` on each line. A `//` inside a string
  # literal would hide the rest of its line; parser/src has none that matter, and a hidden
  # violation would still need to pass review.
  code="$(sed -E 's#//.*$##' "$file")"
  for ((i = 0; i < ${#checks[@]}; i += 2)); do
    what="${checks[i]}"
    re="${checks[i + 1]}"
    while IFS= read -r hit; do
      [[ -z "$hit" ]] && continue
      line="${hit%%:*}"
      allowed=0
      for a in "${ALLOW[@]+"${ALLOW[@]}"}"; do
        [[ "$rel:$(sed -n "${line}p" "$file")" == *"$a"* ]] && allowed=1
      done
      ((allowed)) || report "$rel:$line: $what"
    done < <(grep -nE "$re" <<< "$code" || true)
  done
done < <(find "$dir" -name '*.rs' -type f -print0)

if ((fail)); then
  echo "check-parser: failed (decision 0017, T1 to T3)" >&2
  exit 1
fi
echo "check-parser: T1 to T3 crate checks pass"
