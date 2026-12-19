#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
lake build Paper21 -- -DwarningAsError=true
lake env lean -DwarningAsError=true scripts/Audit.lean
