#!/usr/bin/env bash
set -euo pipefail

# Official exit-code-gated, warning-checked Lean 4.36.0 audit wrapper for Paper 20.
# Runs `lake build` (failing on any warning in Paper20/), followed by
# `lake env lean scripts/Audit.lean` (failing on any warning or audit error).
# Prints the definitive AUDIT PASS banner ONLY AFTER all checks exit with status 0.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
LAKE_BIN="${LAKE_BIN:-$(command -v lake || echo /home/mihai/.elan/bin/lake)}"

if [[ ! -x "$LAKE_BIN" ]]; then
  echo "ERROR: lake executable not found (set LAKE_BIN or add lake to PATH)." >&2
  exit 1
fi

BUILD_LOG="$(mktemp)"
AUDIT_LOG="$(mktemp)"
COMBINED_AUDIT="$(mktemp --suffix=.lean)"
trap 'rm -f "$BUILD_LOG" "$AUDIT_LOG" "$COMBINED_AUDIT"' EXIT

cd "$LEAN_DIR"
# Avoid running every kernel disk reduction at once on a clean build.
# Keep the warning check over all stages, including cached build output.
build_paper20_stage() {
  "$LAKE_BIN" build "$@" 2>&1 | tee -a "$BUILD_LOG"
}

build_paper20_stage Paper20.SharpCases
build_paper20_stage Paper20.DirectionalMaximum
build_paper20_stage Paper20.OneFiniteDisks Paper20.ExactCover
build_paper20_stage Paper20.ExactBatch0 Paper20.ExactBatch1 Paper20.ExactBatch2
build_paper20_stage Paper20.ExactBatch3 Paper20.ExactBatch4 Paper20.ExactBatch5
build_paper20_stage Paper20.ExactBatch6
build_paper20_stage
if grep -E "warning: Paper20(/|\.lean)" "$BUILD_LOG" >/dev/null 2>&1; then
  echo "AUDIT FAILURE: Paper20 Lean build emitted warnings!" >&2
  exit 1
fi

# Run Audit.lean followed immediately by a post-EOF final-environment stray-declaration check
# so no declaration appended after Audit.lean's `#eval` block can escape detection.
cat scripts/Audit.lean > "$COMBINED_AUDIT"
cat >> "$COMBINED_AUDIT" <<'EOF'

#eval show _root_.Lean.Meta.MetaM Unit from do
  let env ← _root_.Lean.MonadEnv.getEnv
  let expSigs := _root_.expectedTheorems.map (fun d => (`AuditSig ++ d).appendAfter "_sig")
  let expPins := _root_.expectedPublicDefs.map (fun d => (`AuditPin ++ d).appendAfter "_pin")
  let expTabs := _root_.expectedTableTheorems
  for (n, _) in env.constants.map₂.toList do
    let un := _root_.Lean.privateToUserName n
    if un.getRoot == `AuditSig && !_root_.Lean.Meta.isMatcherCore env n && !expSigs.contains n then
      throwError "AUDIT FAILURE: post-EOF stray AuditSig declaration {n}"
    if un.getRoot == `AuditPin && !_root_.Lean.Meta.isMatcherCore env n && !expPins.contains n then
      throwError "AUDIT FAILURE: post-EOF stray AuditPin declaration {n}"
    if un.getRoot == `AuditTable && !_root_.Lean.Meta.isMatcherCore env n && !expTabs.contains n then
      throwError "AUDIT FAILURE: post-EOF stray AuditTable declaration {n}"
  _root_.IO.println "AUDIT FINAL ENV OK"
EOF

"$LAKE_BIN" env lean "$COMBINED_AUDIT" 2>&1 | tee "$AUDIT_LOG"
if grep -E "warning:" "$AUDIT_LOG" >/dev/null 2>&1; then
  echo "AUDIT FAILURE: scripts/Audit.lean emitted warnings!" >&2
  exit 1
fi

EXPECTED_INV="AUDIT INVENTORY OK: 483/483 mechanically-linked named theorems, 160/160 mechanically-linked pinned public definitions, 56/56 compiler-aux defs, 145/145 compiler-aux thms (1413 namespace theorems, 4159 imported Paper20 declarations; axioms subset of [propext, Classical.choice, Quot.sound])."
OK_COUNT="$(grep -Fx -c "$EXPECTED_INV" "$AUDIT_LOG" || true)"
if [[ "$OK_COUNT" -ne 1 ]]; then
  echo "AUDIT FAILURE: expected exactly 1 exact AUDIT INVENTORY OK record in Audit.lean output, got $OK_COUNT!" >&2
  exit 1
fi
FINAL_COUNT="$(grep -Fx -c "AUDIT FINAL ENV OK" "$AUDIT_LOG" || true)"
if [[ "$FINAL_COUNT" -ne 1 ]]; then
  echo "AUDIT FAILURE: expected exactly 1 AUDIT FINAL ENV OK record after EOF, got $FINAL_COUNT!" >&2
  exit 1
fi

echo "AUDIT PASS: 483/483 mechanically-linked named theorems, 160/160 mechanically-linked pinned public definitions, 56/56 compiler-aux defs, 145/145 compiler-aux thms (1413 namespace theorems, 4159 imported Paper20 declarations; 0 Paper20 warnings; axioms subset of [propext, Classical.choice, Quot.sound])."
