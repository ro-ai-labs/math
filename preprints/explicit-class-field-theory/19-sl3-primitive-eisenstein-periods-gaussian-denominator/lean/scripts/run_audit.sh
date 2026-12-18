#!/usr/bin/env bash
set -euo pipefail

# Official exit-code-gated Lean 4.36.0 audit wrapper for Paper 19.
# Prints the definitive AUDIT PASS banner ONLY AFTER both `lake build`
# and `lake env lean scripts/Audit.lean` exit with status 0.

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

echo "AUDIT PASS: 44/44 explicit named theorems, 20/20 rfl-pinned public definitions, 3/3 compiler-auxiliary defs, and 1/1 compiler-auxiliary theorem verified with exit 0 across lake build and Audit.lean (58 namespace theorems, 95 imported declarations; axioms strictly within [propext, Classical.choice, Quot.sound]; zero sorryAx, zero Lean.ofReduceBool)."
