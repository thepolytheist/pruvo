#!/usr/bin/env bash
# Fetch the HTML reference tokenizers pinned in PINS.md (lexbor, html5ever, validator.nu and parse5), and
# build their drivers (formats/html/fuzz/refs/) into ./formats/html/fuzz/build. Git checks lexbor and
# validator.nu against the commits, Cargo html5ever against its Cargo.lock, and npm parse5 against its
# package-lock.json. Not committed; fetched on demand. Needs git, a C compiler, CMake, Cargo, Node.js
# with npm, and a JDK of version 17 or later.
set -euo pipefail

LEXBOR_COMMIT=3a79abc17bacc2a4cec2cfa86caae8327b9d0865
VALIDATOR_NU_COMMIT=48e9ea2532ffeb2ef3f1a7f39fe8d4a92340b453

root="$(cd "$(dirname "$0")/.." && pwd)"
refs="$root/formats/html/fuzz/refs"
dest="$root/formats/html/fuzz/build"

fetch() { # name, repository, commit
  local src="$dest/$1"
  if [[ -f "$src/.pinned-$3" ]]; then
    return
  fi
  rm -rf "$src"
  git init -q "$src"
  git -C "$src" fetch -q --depth 1 "$2" "$3"
  git -C "$src" -c advice.detachedHead=false checkout -q FETCH_HEAD
  test "$(git -C "$src" rev-parse HEAD)" = "$3"
  touch "$src/.pinned-$3"
}

mkdir -p "$dest"
fetch lexbor https://github.com/lexbor/lexbor.git "$LEXBOR_COMMIT"
cmake -S "$dest/lexbor" -B "$dest/lexbor/out" -DCMAKE_BUILD_TYPE=Release -DLEXBOR_BUILD_SHARED=OFF \
  -DLEXBOR_BUILD_STATIC=ON -DCMAKE_C_FLAGS=-w >/dev/null
cmake --build "$dest/lexbor/out" --parallel >/dev/null
"${CC:-cc}" -O2 -Wall -Werror -isystem "$dest/lexbor/source" -DLEXBOR_STATIC -o "$dest/ref-lexbor" \
  "$refs/lexbor.c" "$dest/lexbor/out/liblexbor_static.a" -lm

cargo build -q --release --locked --manifest-path "$refs/html5ever/Cargo.toml" --target-dir "$dest/html5ever"
cp "$dest/html5ever/release/ref-html5ever" "$dest/ref-html5ever"

fetch validator-nu https://github.com/validator/htmlparser.git "$VALIDATOR_NU_COMMIT"
javac -nowarn -proc:none -Xlint:none -sourcepath "$dest/validator-nu/src" -d "$dest/validator-nu/out" \
  "$refs/ValidatorNu.java"

mkdir -p "$dest/parse5"
cp "$refs/parse5/"* "$dest/parse5/"
(cd "$dest/parse5" && npm ci --silent --ignore-scripts --no-audit --no-fund)

echo "Built the HTML reference drivers in $dest"
