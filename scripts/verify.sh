#!/usr/bin/env bash
# Compare every Challenge with its Solution as Palomar does: with the `lake comparator` of this
# project's toolchain, replaying the proofs in Lean's kernel and in the independent kernel con-ron.
# (Lean 4.38.0-rc2 does not ship the third checker, NanoDa.) Run `lake build` first.
set -euo pipefail
cd "$(dirname "$0")/.."
prefix=$(lean --print-prefix)
for dir in "${@:-CyclicColoring PermutationPolytopes/Degree PermutationPolytopes/Faces}"; do
  for d in $dir; do
    config=$(mktemp)
    python3 - "$d/comparator.json" "$config" "$prefix" <<'PY'
import json, pathlib, sys
source, target, prefix = sys.argv[1:]
config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
config["external_kernels"] = {"con-ron": [f"{prefix}/bin/con-ron"]}
pathlib.Path(target).write_text(json.dumps(config))
PY
    echo "== $d"
    lake comparator --config "$config"
    rm -f "$config"
  done
done
