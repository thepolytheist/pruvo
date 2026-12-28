#!/usr/bin/env bash
# The benchmarks of decision 0026: the pinned libxml2 against libpruvo_xml_ffi through the same C
# program (formats/xml/bench/readmem.c, xmlReadMemory then xmlFreeDoc), and pruvo's verified parse alone
# (formats/xml/ffi/core/examples/bench_parse.rs), over the generated corpus (formats/xml/bench/gen.py) and the W3C suite's
# documents listed in formats/xml/bench/small.txt. Writes formats/xml/docs/bench.md and formats/xml/docs/bench.tsv
# (scripts/bench_report.py); both are generated, never edited by hand.
#
#   scripts/bench.sh              run everything and write the report (about 10 minutes)
#   scripts/bench.sh --manifest   rewrite formats/xml/bench/small.txt from the suite documents both accept
#
# Needs the pinned libxml2 (scripts/fetch-libxml2.sh) and W3C suite (scripts/fetch-xmlts.sh),
# which this fetches when missing, a C compiler, cargo and Python 3.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
work="${PRUVO_BENCH_WORK:-$root/target/bench}"
mkdir -p "$work"
# Absolute, since the manifest is taken from inside the suite's directory.
work="$(cd "$work" && pwd)"

scripts/fetch-libxml2.sh >/dev/null
scripts/fetch-xmlts.sh >/dev/null
cargo build -q --release -p pruvo-xml-ffi
cargo build -q --release -p pruvo-xml-ffi-core --example bench_parse

cc="${CC:-cc}"
cflags=(-O2 -Wall -Wextra -I formats/xml/ffi/libxml2/include)
"$cc" "${cflags[@]}" formats/xml/bench/readmem.c -o "$work/readmem-libxml2" \
  -L formats/xml/ffi/libxml2/lib -Wl,-rpath,"$root/formats/xml/ffi/libxml2/lib" -lxml2
"$cc" "${cflags[@]}" formats/xml/bench/readmem.c -o "$work/readmem-pruvo" \
  -L target/release -Wl,-rpath,"$root/target/release" -lpruvo_xml_ffi
parse="$root/target/release/examples/bench_parse"

if [[ "${1:-}" == --manifest ]]; then
  mapfile -t all < <(cd formats/xml/oracle/xmlts && find . -name '*.xml' | sed 's|^\./||' | LC_ALL=C sort)
  ( cd formats/xml/oracle/xmlts
    "$work/readmem-libxml2" check "${all[@]}" > "$work/rejected-libxml2" 2>/dev/null
    "$work/readmem-pruvo" check "${all[@]}" > "$work/rejected-pruvo" 2>/dev/null )
  printf '%s\n' "${all[@]}" | LC_ALL=C sort \
    | comm -23 - <(LC_ALL=C sort -u "$work/rejected-libxml2" "$work/rejected-pruvo") > "$work/small.txt"
  # Replaced whole, so an interrupted refresh leaves the reviewed manifest as it was.
  mv "$work/small.txt" formats/xml/bench/small.txt
  echo "formats/xml/bench/small.txt: $(wc -l < formats/xml/bench/small.txt) suite documents both accept"
  exit 0
fi

python3 -I formats/xml/bench/gen.py "$work/corpus"
mapfile -t manifest < <(sed 's|^|formats/xml/oracle/xmlts/|' formats/xml/bench/small.txt)
mapfile -t generated < <(find "$work/corpus/small" -name '*.xml' | LC_ALL=C sort)

# A manifest document either parser now rejects is reported, and left out of the batch rather
# than failing it.
"$work/readmem-libxml2" check "${manifest[@]}" > "$work/now-rejected" 2>/dev/null
"$work/readmem-pruvo" check "${manifest[@]}" >> "$work/now-rejected" 2>/dev/null
mapfile -t batch < <(printf '%s\n' "${manifest[@]}" | grep -vxF -f "$work/now-rejected" || true)
batch+=("${generated[@]}")

raw="$work/times.tsv"
: > "$raw"
for kind in large entity ns; do
  for size in 100k 1m 10m; do
    f="$work/corpus/$kind-$size.xml"
    echo "timing $kind-$size" >&2
    "$work/readmem-libxml2" time "$kind-$size/libxml2" "$f" >> "$raw"
    "$work/readmem-pruvo" time "$kind-$size/pruvo" "$f" >> "$raw"
    "$parse" "$kind-$size/pruvo-parse" "$f" >> "$raw"
  done
done
echo "timing small (${#batch[@]} documents)" >&2
"$work/readmem-libxml2" time small/libxml2 "${batch[@]}" >> "$raw"
"$work/readmem-pruvo" time small/pruvo "${batch[@]}" >> "$raw"
"$parse" small/pruvo-parse "${batch[@]}" >> "$raw"

BENCH_CC="$cc" python3 -I scripts/bench_report.py "$raw" "$work/corpus" "$work/now-rejected" "${#batch[@]}" \
  formats/xml/docs/bench.md formats/xml/docs/bench.tsv
