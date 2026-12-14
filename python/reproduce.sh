#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="${ROOT_DIR}/src${PYTHONPATH:+:${PYTHONPATH}}"
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1

echo "=== [1/7] Verifying certified results checksums (Papers 0–10) ==="
(cd "${ROOT_DIR}/results" && sha256sum --quiet -c SHA256SUMS && echo "  [OK] results/SHA256SUMS (33 files) verified")
(cd "${ROOT_DIR}/paper0_conic_sections" && sha256sum --quiet -c SHA256SUMS && echo "  [OK] paper0_conic_sections/SHA256SUMS (14 files) verified")

echo ""
echo "=== [2/7] Verifying Paper 0 genus-two trace census ==="
(cd "${ROOT_DIR}/paper0_conic_sections" && python3 -B sextic_zeta_reconstruction.py --verify sextic_zeta_reconstruction.json)

echo ""
echo "=== [3/7] Running ecdlp-barriers verification suite (Papers 1–5) ==="
python3 -B -m ecdlp_barriers.cli verify "$@"

echo ""
echo "=== [4/7] Running Paper 07 live deterministic dry-run audit ==="
python3 -B "${ROOT_DIR}/scripts/audit_paper07.py" --dry-run

echo ""
echo "=== [5/7] Running Paper 08 live deterministic dry-run audit ==="
python3 -B "${ROOT_DIR}/scripts/audit_paper08.py" --dry-run

echo ""
echo "=== [6/7] Running Paper 09 live deterministic dry-run audit ==="
python3 -B "${ROOT_DIR}/scripts/audit_paper09.py" --dry-run

echo ""
echo "=== [7/7] Running Paper 10 live deterministic dry-run audit ==="
python3 -B "${ROOT_DIR}/scripts/audit_paper10.py" --dry-run
