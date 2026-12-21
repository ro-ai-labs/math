#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

cd "$(dirname "$0")/.."
lake build Paper22
lake env lean -DwarningAsError=true Paper22/KummerPascal.lean
lake env lean -DwarningAsError=true scripts/Audit.lean
