#!/usr/bin/env bash
# Fetch the TOML reference parsers pinned in PINS.md (tomli, toml-rs, toml++ and BurntSushi/toml), and
# build their drivers (formats/toml/fuzz/refs/) into ./formats/toml/fuzz/build. Git checks tomli and
# toml++ against the commits, Cargo and Go the others against Cargo.lock and go.sum. Not committed;
# fetched on demand. Needs git, a C++20 compiler, Cargo and Go.
set -euo pipefail

TOMLI_COMMIT=a2a578949199336ebc3884eeba4aede87da41ef2
TOMLPLUSPLUS_COMMIT=a83e36dcb7efcd5490f4e4382a37c3417a07db41

root="$(cd "$(dirname "$0")/.." && pwd)"
refs="$root/formats/toml/fuzz/refs"
dest="$root/formats/toml/fuzz/build"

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
fetch tomli https://github.com/hukkin/tomli.git "$TOMLI_COMMIT"
fetch tomlplusplus https://github.com/marzer/tomlplusplus.git "$TOMLPLUSPLUS_COMMIT"
"${CXX:-c++}" -std=c++20 -O2 -Wall -Werror -isystem "$dest/tomlplusplus/include" \
  -o "$dest/ref-tomlplusplus" "$refs/tomlplusplus.cpp"
cargo build -q --release --locked --manifest-path "$refs/toml-rs/Cargo.toml" --target-dir "$dest/toml-rs"
cp "$dest/toml-rs/release/ref-toml-rs" "$dest/ref-toml-rs"
(cd "$refs/burntsushi" && go build -mod=readonly -o "$dest/ref-burntsushi" .)
echo "Built the TOML reference drivers in $dest"
