#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
lake build Paper21
lake env lean -DwarningAsError=true Paper21/BalancedPolarization.lean
lake env lean -DwarningAsError=true scripts/Audit.lean
