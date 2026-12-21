#!/usr/bin/env bash
set -euo pipefail

# Official exit-code-gated Lean 4.36.0 audit wrapper for Paper 18.
# Print AUDIT PASS only after the build and both Lean checks succeed.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
LAKE_BIN="${LAKE_BIN:-$(command -v lake || echo /home/mihai/.elan/bin/lake)}"

if [[ ! -x "$LAKE_BIN" ]]; then
  echo "ERROR: lake executable not found (set LAKE_BIN or add lake to PATH)." >&2
  exit 1
fi

cd "$LEAN_DIR"
"$LAKE_BIN" build
"$LAKE_BIN" env lean scripts/Audit.lean
"$LAKE_BIN" env lean -DwarningAsError=true scripts/SharpCokernel.lean

echo "AUDIT PASS: Paper18 has 51/51 named theorems, 20/20 rfl-pinned public definitions, 11/11 compiler-auxiliary definitions and 17/17 compiler-auxiliary theorems (102 namespace theorems, 156 imported declarations). The separate SharpCokernel check passed for 8/8 named theorems. Both checks restrict axioms to [propext, Classical.choice, Quot.sound]."
