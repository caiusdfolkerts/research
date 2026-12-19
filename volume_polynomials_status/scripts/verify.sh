#!/usr/bin/env bash
# Run the checks on the current checkout. No downloads beyond ordinary Lake
# dependency resolution are requested. See docs/Reproduce.md for the cache.
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:---compare}"
if [[ $# -gt 1 ]]; then
  echo "Usage: bash scripts/verify.sh [--audit|--compare|--all]" >&2
  exit 2
fi
case "$mode" in
  --audit|--compare|--all) ;;
  *) echo "Usage: bash scripts/verify.sh [--audit|--compare|--all]" >&2; exit 2 ;;
esac

python3 scripts/preflight.py
lake build
lake build Solution Challenge

# Make the named reports visible even when Lake reuses cached target builds.
dir=".lake/heine-shephard-checks"
mkdir -p "$dir"
lake env lean source/verification/Assertions.lean > "$dir/axioms.txt"
lake env lean source/verification/Examples.lean

args=("$dir/owners.txt" "$dir/runtime.txt")
graph="$dir/library.ndjson"
if [[ "$mode" == --all ]]; then
  args+=("$graph")
fi
lake env lean --run source/verification/Audit.lean "${args[@]}" | tee "$dir/audit.txt"
python3 scripts/preflight.py --owners "$dir/owners.txt"

if [[ "$mode" != --audit ]]; then
  lake comparator --config comparator.json
fi
if [[ "$mode" == --all ]]; then
  lake env leanchecker --from-export "$graph"
  lake env leanchecker-paranoid --from-export "$graph"
  lake env lean4lean --import "$graph"
  lake env con-ron --jobs=2 --verified "$graph"
  python3 scripts/nanoda.py "$graph" "$dir/nanoda.json"
  lake env nanoda_bin "$dir/nanoda.json"
fi
printf 'Checks completed (%s). Reports under %s.\n' "$mode" "$dir"
