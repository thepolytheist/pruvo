#!/usr/bin/env bash
# Fetch the JSON reference parsers pinned in PINS.md (yyjson and RapidJSON), and build their drivers
# (formats/json/fuzz/refs/) into ./formats/json/fuzz/build. Git checks the sources against the
# commits. Not committed; fetched on demand. Needs git, a C compiler and a C++ compiler.
set -euo pipefail

YYJSON_COMMIT=6447536015f3d600f3d65323b10976103b337ca7
RAPIDJSON_COMMIT=297637bc0a0f00dc504dbc1a47ebdaa577f8ae19

root="$(cd "$(dirname "$0")/.." && pwd)"
refs="$root/formats/json/fuzz/refs"
dest="$root/formats/json/fuzz/build"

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
fetch yyjson https://github.com/ibireme/yyjson.git "$YYJSON_COMMIT"
fetch rapidjson https://github.com/Tencent/rapidjson.git "$RAPIDJSON_COMMIT"
"${CC:-cc}" -O2 -Wall -Werror -I"$dest/yyjson/src" -o "$dest/ref-yyjson" \
  "$refs/yyjson.c" "$dest/yyjson/src/yyjson.c"
"${CXX:-c++}" -O2 -Wall -Werror -I"$dest/rapidjson/include" -o "$dest/ref-rapidjson" \
  "$refs/rapidjson.cpp"
echo "Built the JSON reference drivers in $dest"
