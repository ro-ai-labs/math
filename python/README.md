# Python Verification & Computational Audit Suite (`ecdlp-barriers` v4.0.0)

This directory contains the reproducible Python library, deterministic audit scripts, SHA-256-certified datasets, figure generators, and automated tests accompanying Papers 0–5 in [`../preprints/`](../preprints/).

## Layout

- [`src/ecdlp_barriers/`](src/ecdlp_barriers/): Core installable package (`11` modules covering holomorphic reciprocity, universal $G_2^*$ Sczech cocycles, Bianchi cup products, mod-$q$ torsion cohomology & direct bar-resolution Hecke extraction, $K_1$-Bessel central $L$-values, Lutz Mordell–Weil certificates, and classical ECDLP barrier closures).
- [`paper0_conic_sections/`](paper0_conic_sections/): Self-contained standard-library verification scripts and certified JSON censuses for **Paper 0** (genus-two trace reconstruction, exceptional scales, secp256k1 support/scale counts, and signed fiber experiments) with `SHA256SUMS`.
- [`results/`](results/): **28** deterministic SHA-256-certified JSON artifacts with [`SHA256SUMS`](results/SHA256SUMS).
- [`scripts/`](scripts/): Deterministic audit runners (`audit_*.py`, supporting `--dry-run`) and publication figure generators (`generate_paper{2,3,4,5}_figure*.py`, writing directly into `../preprints/0X-.../figures/`).
- [`tests/test_all.py`](tests/test_all.py): **33** automated regression and mathematical verification tests (`pytest -v`).

## Quickstart

From `python/`:

```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"

# End-to-end verification (checksums + Paper 0 census + 6 CLI suites, ~12s)
./reproduce.sh

# Full 33-test pytest suite (~90s)
pytest -v

# Regenerate all 7 publication figures (requires matplotlib)
python3 scripts/generate_paper2_figures.py
python3 scripts/generate_paper3_figure.py
python3 scripts/generate_paper4_figure.py
python3 scripts/generate_paper5_figure.py

# Run standalone deterministic audits (dry-run preserves checksums)
python3 scripts/audit_bianchi_homomorphisms_and_knots.py
python3 scripts/audit_universal_sczech_and_two_bridge.py
python3 scripts/audit_bianchi_cup_products.py --dry-run
python3 scripts/audit_bianchi_torsion_and_lvalues.py --dry-run
```
