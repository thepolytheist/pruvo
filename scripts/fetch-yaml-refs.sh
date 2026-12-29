#!/usr/bin/env bash
# Fetch the YAML reference parsers pinned in PINS.md (libfyaml, saphyr, eemeli/yaml, snakeyaml-engine,
# libyaml and js-yaml), and build their drivers (formats/yaml/fuzz/refs/) into ./formats/yaml/fuzz/build. Git checks
# libfyaml, libyaml and saphyr against the commits, npm checks eemeli/yaml and js-yaml against their package-lock.json, and
# snakeyaml-engine's archive is checked here. Not committed; fetched on demand. Needs git, a C compiler,
# CMake, Cargo, Node.js with npm, and a JDK of version 21 or later.
set -euo pipefail

LIBFYAML_COMMIT=096a91a6c7199ace63756c1a2c7e44b7f0c52432
LIBYAML_COMMIT=2c891fc7a770e8ba2fec34fc6b545c672beb37e6
SNAKEYAML_ENGINE_VERSION=3.2
SNAKEYAML_ENGINE_SHA256=88d816316a19c6e7c48b04dc7374522ad436fa51ab105407e95b991f86d21167

root="$(cd "$(dirname "$0")/.." && pwd)"
refs="$root/formats/yaml/fuzz/refs"
dest="$root/formats/yaml/fuzz/build"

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

build() { # name, target, its CMake options
  local src="$dest/$1" target="$2"
  shift 2
  cmake -S "$src" -B "$src/out" -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF -DBUILD_TESTING=OFF "$@" >/dev/null
  cmake --build "$src/out" --target "$target" --parallel >/dev/null
}

mkdir -p "$dest"
fetch libfyaml https://github.com/pantoniou/libfyaml.git "$LIBFYAML_COMMIT"
build libfyaml fyaml_static -DENABLE_NETWORK=OFF -DENABLE_REFLECTION=OFF -DENABLE_PYTHON_BINDINGS=OFF
"${CC:-cc}" -O2 -Wall -Werror -isystem "$dest/libfyaml/include" -o "$dest/ref-libfyaml" \
  "$refs/libfyaml.c" "$dest/libfyaml/out/libfyaml_static.a" -lm -lpthread

fetch libyaml https://github.com/yaml/libyaml.git "$LIBYAML_COMMIT"
build libyaml yaml -DCMAKE_POLICY_VERSION_MINIMUM=3.5
"${CC:-cc}" -O2 -Wall -Werror -isystem "$dest/libyaml/include" -o "$dest/ref-libyaml" \
  "$refs/libyaml.c" "$dest/libyaml/out/libyaml.a"

cargo build -q --release --locked --manifest-path "$refs/saphyr/Cargo.toml" --target-dir "$dest/saphyr"
cp "$dest/saphyr/release/ref-saphyr" "$dest/ref-saphyr"
cp "$dest/saphyr/release/load" "$dest/load-saphyr"

for package in eemeli js-yaml; do
  mkdir -p "$dest/$package"
  cp "$refs/$package/"* "$refs/values.js" "$dest/$package/"
  (cd "$dest/$package" && npm ci --silent --ignore-scripts --no-audit --no-fund)
done

jar="$dest/snakeyaml-engine.jar"
if ! echo "$SNAKEYAML_ENGINE_SHA256  $jar" | sha256sum --check --quiet >/dev/null 2>&1; then
  curl -sSfL -o "$jar" "https://repo1.maven.org/maven2/org/snakeyaml/snakeyaml-engine/$SNAKEYAML_ENGINE_VERSION/snakeyaml-engine-$SNAKEYAML_ENGINE_VERSION.jar"
  echo "$SNAKEYAML_ENGINE_SHA256  $jar" | sha256sum --check --quiet
fi
javac -cp "$jar" -d "$dest/snakeyaml" "$refs/SnakeYaml.java" "$refs/LoadSnakeYaml.java"
echo "Built the YAML reference drivers in $dest"
