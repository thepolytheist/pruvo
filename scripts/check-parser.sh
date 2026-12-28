#!/usr/bin/env bash
# The crate checks for T1 to T3 (decision 0017, "T1 to T3"; decision 0018, step 1): fail unless
# the code of formats/xml/parser/src, comments aside (line and nested block comments),
#   1. keeps #![forbid(unsafe_code)] at the crate root of lib.rs (T1, with Verus's bounds and
#      overflow checks);
#   2. has no assume, admit, external_body, external or assume_specification outside ALLOW below;
#   3. has no exec_allows_no_decreases_clause, so every loop and recursive exec function carries
#      a decreases clause that Verus checks (T3);
#   4. has no unwrap, expect, panic! or unreachable! (T2; indexing and arithmetic are checked by
#      Verus itself);
#   5. reads no source from outside formats/xml/parser/src (#[path], include!) and has no symlinks, so the
#      files scanned are the files compiled.
# Decision 0017's last check, cargo verus verify --workspace, is CI's Verus job.
# Usage: scripts/check-parser.sh [dir]   (dir defaults to formats/xml/parser/src)
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
dir="${1:-$root/formats/xml/parser/src}"

# Exceptions to check 2, as "file:pattern" lines. Decision 0017 keeps this list; it is empty.
ALLOW=()

fail=0
report() {
  echo "check-parser: $1" >&2
  fail=1
}

# A Rust file as code only: `//` line comments, nested `/* */` block comments and the string and
# character literals (raw ones too) are replaced by spaces, newlines kept, so line numbers still
# match. So neither a comment nor a literal can hide a violation, satisfy a check, or be taken
# for one.
strip_comments() {
  python3 -c '
import sys
s = open(sys.argv[1], encoding="utf-8").read()
def blank(t):
    return "".join("\n" if ch == "\n" else " " for ch in t)
out, i, n, depth = [], 0, len(s), 0
while i < n:
    c = s[i]
    if depth:
        if s.startswith("/*", i):
            depth += 1; out.append("  "); i += 2
        elif s.startswith("*/", i):
            depth -= 1; out.append("  "); i += 2
        else:
            out.append("\n" if c == "\n" else " "); i += 1
    elif s.startswith("//", i):
        while i < n and s[i] != "\n":
            out.append(" "); i += 1
    elif s.startswith("/*", i):
        depth = 1; out.append("  "); i += 2
    elif c == "r" and (i == 0 or not (s[i - 1].isalnum() or s[i - 1] == "_") or (s[i - 1] in "bc" and (i < 2 or not (s[i - 2].isalnum() or s[i - 2] == "_")))) \
            and i + 1 < n and s[i + 1] in "\"#":
        k = i + 1
        while k < n and s[k] == "#":
            k += 1
        if k < n and s[k] == "\"":
            end = s.find("\"" + "#" * (k - i - 1), k + 1)
            j = n - 1 if end < 0 else end + (k - i - 1)
            out.append(blank(s[i:j + 1])); i = j + 1
        else:
            out.append(c); i += 1
    elif c == "\"":
        j = i + 1
        while j < n and s[j] != "\"":
            j += 2 if s[j] == "\\" else 1
        out.append(blank(s[i:j + 1])); i = j + 1
    elif c == "\x27" and i + 2 < n and (s[i + 1] == "\\" or s[i + 2] == "\x27"):
        j = s.find("\x27", i + 2) if s[i + 1] == "\\" else i + 2
        j = n - 1 if j < 0 else j
        out.append(blank(s[i:j + 1])); i = j + 1
    else:
        out.append(c); i += 1
sys.stdout.write("".join(out))
' "$1"
}

lib="$(strip_comments "$dir/lib.rs")" || report "$dir/lib.rs: cannot be read"
# The attribute must be one of the crate root's leading inner attributes (`#![...]` lines before
# any item); the same line inside a module would govern only that module.
# Read with bracket matching, so an attribute that spans lines is taken whole; literals are
# already blanked, so their brackets do not count. Each attribute is printed on one line.
root_attrs="$(python3 -c '
import sys
s, i = sys.stdin.read(), 0
n = len(s)
while True:
    while i < n and s[i].isspace():
        i += 1
    if not s.startswith("#![", i):
        break
    depth, j = 0, i + 2
    while j < n:
        depth += {"[": 1, "]": -1}.get(s[j], 0)
        j += 1
        if depth == 0:
            break
    print(" ".join(s[i:j].split()))
    i = j
' <<< "${lib:-}")"
if ! grep -qE '^[[:space:]]*#!\[forbid\(unsafe_code\)\][[:space:]]*$' <<< "$root_attrs"; then
  report "$dir/lib.rs: #![forbid(unsafe_code)] is missing (T1)"
fi

# Each check: a description, then an extended regular expression matched outside comments. Names
# are matched as whole words, alone: not as calls, macros or paths, so no spacing, comment or line
# break between their tokens hides them.
checks=(
  "T1/T2 trusted assumption (assume, admit, external_body, external, assume_specification)"
  '\bassume\b|\badmit\b|\bexternal_body\b|\bexternal\b|\bassume_specification\b'
  "T3 loop or recursion without a checked decreases clause"
  'exec_allows_no_decreases_clause'
  "T2 possible panic (unwrap, expect, panic!, unreachable!)"
  '\bunwrap\b|\bexpect\b|\bpanic\b|\bunreachable\b'
  "source read from outside the scanned files (include!)"
  '\binclude(_str|_bytes)?\b'
)

# The line of every attribute that names a path, read whole by bracket matching (literals are
# blanked already), so one written across lines is found too: such an attribute, cfg_attr
# included, can compile a file outside the scanned files.
path_attrs() {
  python3 -c '
import re, sys
s, i = sys.stdin.read(), 0
while True:
    i = s.find("#", i)
    if i < 0:
        break
    j = i + 1
    if j < len(s) and s[j] == "!":
        j += 1
    while j < len(s) and s[j].isspace():
        j += 1
    if j >= len(s) or s[j] != "[":
        i += 1
        continue
    depth, k = 0, j
    while k < len(s):
        depth += {"[": 1, "]": -1}.get(s[k], 0)
        k += 1
        if depth == 0:
            break
    if re.search(r"\bpath\s*=", s[j:k]):
        print(s.count("\n", 0, i) + 1)
    i = k
'
}

# The crate root is formats/xml/parser/src/lib.rs only while the manifest does not choose another.
manifest="$(dirname "$dir")/Cargo.toml"
# Read as TOML, so every spelling of the table ([lib], [ lib ], ["lib"], lib.path = ...) is seen.
if [[ -f "$manifest" ]]; then
  has_lib="$(python3 -c 'import sys, tomllib; print("lib" in tomllib.load(open(sys.argv[1], "rb")))' "$manifest")" \
    || report "${manifest#"$root"/}: cannot be read as TOML"
  if [[ "${has_lib:-}" == True ]]; then
    report "${manifest#"$root"/}: a lib table, which could move the crate root this check reads"
  fi
fi

# The files to scan, listed first so that a failure to list them fails the check.
list="$(mktemp)"
trap 'rm -f "$list"' EXIT
find "$dir" -name '*.rs' -type f -print0 > "$list"
[[ -s "$list" ]] || report "$dir: no Rust files found"
# The scan reads regular files only, so a symlink (which the compiler would follow) is refused
# rather than skipped.
while IFS= read -r -d '' link; do
  report "${link#"$root"/}: a symlink, which this check does not scan"
done < <(find "$dir" -type l -print0)

while IFS= read -r -d '' file; do
  rel="${file#"$root"/}"
  code="$(strip_comments "$file")"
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
    done < <(grep -nE "$re" <<< "$code" || [[ $? == 1 ]] || echo "0:grep failed")
  done
  lines="$(path_attrs <<< "$code")" || report "$rel: the attribute scan failed"
  for line in $lines; do
    report "$rel:$line: source read from outside the scanned files (a path attribute)"
  done
done < "$list"

if ((fail)); then
  echo "check-parser: failed (decision 0017, T1 to T3)" >&2
  exit 1
fi
echo "check-parser: T1 to T3 crate checks pass"
