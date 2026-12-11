#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="${ROOT_DIR}/src${PYTHONPATH:+:${PYTHONPATH}}"
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1

echo "=== Verifying certified results checksums ==="
(cd "${ROOT_DIR}/results" && sha256sum --quiet -c SHA256SUMS && echo "  [OK] results/SHA256SUMS verified")

echo ""
echo "=== Running ecdlp-barriers verification suite ==="
python3 -B -m ecdlp_barriers.cli verify "$@"
