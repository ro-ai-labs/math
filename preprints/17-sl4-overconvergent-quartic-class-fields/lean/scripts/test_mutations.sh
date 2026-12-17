#!/usr/bin/env bash
set -euo pipefail

# Negative mutation harness for Paper 17 Lean 4.36.0 audit.
# 1. Copies lean/ into a temporary directory (never mutates the repository).
# 2. First asserts a CLEAN BASELINE PASS (exit 0 + prints AUDIT PASS).
# 3. Tests 7 targeted negative mutations (including a false definition-pinning example
#    inside scripts/Audit.lean and a `match_`-prefixed unpinned public definition),
#    requiring for EVERY mutation:
#      (a) exit code != 0,
#      (b) AUDIT PASS is NEVER printed, and
#      (c) the specific expected diagnostic category appears in output.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC_LEAN="$(cd "$SCRIPT_DIR/.." && pwd)"
TMP_ROOT="/tmp/p17_lean_mut_test_$$"
rm -rf "$TMP_ROOT"
mkdir -p "$TMP_ROOT"
trap 'rm -rf "$TMP_ROOT"' EXIT

prep_copy() {
  local dst="$1"
  cp -a "$SRC_LEAN" "$dst"
  if [[ -f "$dst/.lake/package-overrides.json" ]]; then
    python3 - "$SRC_LEAN" "$dst/.lake/package-overrides.json" <<'PY'
import json, os, sys
src_lean, po = sys.argv[1], sys.argv[2]
with open(po, "r", encoding="utf-8") as f:
    data = json.load(f)
for pkg in data.get("packages", []):
    d = pkg.get("dir")
    if isinstance(d, str) and not os.path.isabs(d):
        pkg["dir"] = os.path.abspath(os.path.join(src_lean, d))
with open(po, "w", encoding="utf-8") as f:
    json.dump(data, f, indent=2)
PY
  fi
}

# Step 0: Clean baseline must PASS!
BASE_DIR="$TMP_ROOT/baseline"
prep_copy "$BASE_DIR"
set +e
base_out="$(cd "$BASE_DIR" && bash scripts/run_audit.sh 2>&1)"
base_rc=$?
set -e
if [[ "$base_rc" -ne 0 ]] || ! echo "$base_out" | grep -q "^AUDIT PASS:"; then
  echo "FAIL [baseline]: clean baseline failed (rc=$base_rc)!"
  echo "$base_out" | tail -n 25
  exit 1
fi
echo "PASS [baseline]: clean run_audit.sh exited 0 and printed AUDIT PASS."

run_mut() {
  local name="$1"
  local file_rel="$2"
  local py_patch="$3"
  local expected_regex="$4"
  local dir="$TMP_ROOT/$name"
  prep_copy "$dir"
  python3 - "$dir/$file_rel" "$py_patch" <<'PY'
import sys
p, code = sys.argv[1], sys.argv[2]
with open(p, "r", encoding="utf-8") as f:
    s = f.read()
ns = {"s": s}
exec(code, ns)
assert ns["s"] != s, "Patch made no change!"
with open(p, "w", encoding="utf-8") as f:
    f.write(ns["s"])
PY
  set +e
  local out
  out="$(cd "$dir" && bash scripts/run_audit.sh 2>&1)"
  local rc=$?
  set -e
  if [[ "$rc" -eq 0 ]]; then
    echo "FAIL [$name]: mutation unexpectedly succeeded (rc=0)!"
    echo "$out" | tail -n 20
    exit 1
  fi
  if echo "$out" | grep -q "AUDIT PASS"; then
    echo "FAIL [$name]: mutation printed AUDIT PASS despite rc=$rc!"
    echo "$out" | tail -n 20
    exit 1
  fi
  if ! echo "$out" | grep -Eq "$expected_regex"; then
    echo "FAIL [$name]: rejected with unexpected diagnostic (did not match /$expected_regex/)!"
    echo "$out" | tail -n 25
    exit 1
  fi
  echo "PASS [$name]: rejected cleanly (rc=$rc, no AUDIT PASS, matched /$expected_regex/)."
}

run_mut "missing_thm" "Paper17/MiracleLevelAndTaylorBasis.lean" \
  's = s.replace("theorem one_inGamma112", "theorem one_inGamma112_renamed")' \
  "Unknown constant \`Paper17\.one_inGamma112\`|missing or is not a theorem"

run_mut "sorry_axiom" "Paper17/MiracleLevelAndTaylorBasis.lean" \
  's = s.replace("end Paper17", "theorem sneaky_sorry : True := by sorry\nend Paper17")' \
  "disallowed axiom sorryAx"

run_mut "weaken_conjunct" "Paper17/MiracleLevelAndTaylorBasis.lean" \
  's = s.replace("((2 ^ 4 - 1 : ℕ) = 15) ∧", "True ∧")' \
  "Type mismatch|type mismatch"

run_mut "hasQuadFactor_false" "Paper17/MiracleLevelAndTaylorBasis.lean" \
  'import re; s = re.sub(r"def hasQuadFactorMod3 \(b₁ b₂ b₃ b₄ : ZMod 3\) : Bool :=.*?\n\ntheorem four_benchmark", "def hasQuadFactorMod3 (_b₁ _b₂ _b₃ _b₄ : ZMod 3) : Bool := false\n\ntheorem four_benchmark", s, flags=re.S)' \
  "decide|rfl|Type mismatch|type mismatch|definitionally equal"

run_mut "unpinned_def" "Paper17/MiracleLevelAndTaylorBasis.lean" \
  's = s.replace("end Paper17", "def sneakyHelper (x : ℤ) : ℤ := x + 1\nend Paper17")' \
  "AUDIT FAILURE: unpinned public definitions.*sneakyHelper"

run_mut "unpinned_match_prefix_def" "Paper17/MiracleLevelAndTaylorBasis.lean" \
  's = s.replace("end Paper17", "def match_sneaky (x : ℤ) : ℤ := x + 1\nend Paper17")' \
  "AUDIT FAILURE: unpinned public definitions.*match_sneaky"

run_mut "false_def_pin_in_audit" "scripts/Audit.lean" \
  's = s.replace("Paper17.quarticVanishingOrder r₂ = r₂ + 1 := rfl", "Paper17.quarticVanishingOrder r₂ = r₂ + 2 := rfl")' \
  "Type mismatch|type mismatch|definitionally equal"

echo "ALL 7 LEAN NEGATIVE MUTATION CONTROLS + CLEAN BASELINE PASSED!"
