#!/bin/bash
# Run in a Lean 4.35.0 environment with the pinned Mathlib oleans.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
modules=(Tables Arithmetic Gauge Geometry Index Root Majorant Split Transfer Series Dot HighModes Result)
lean --version
for m in "${modules[@]}"; do
  echo "Elaborating $m"
  lean -j3 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for m in "${modules[@]}"; do leanchecker --verbose "$m"; done
echo 'Replay exit code 0'
