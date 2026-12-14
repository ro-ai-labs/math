# Python Verification & Computational Audit Suite (`ecdlp-barriers` v4.8.0)

This directory contains the reproducible Python library, deterministic audit scripts, exact characteristic-$0$ symbolic verifiers, SHA-256-certified datasets, figure generators, and automated tests accompanying **Papers 0–11** in [`../preprints/`](../preprints/).

## Layout

- [`src/ecdlp_barriers/`](src/ecdlp_barriers/): Core installable package (`18` pure-Python modules covering holomorphic reciprocity, universal $G_2^*$ Sczech cocycles, Bianchi cup products, mod-$q$ torsion cohomology & direct bar-resolution Hecke extraction, higher-rank $\mathrm{SL}_3(\mathcal{O}_K)$ $2$-cocycles, Gaussian Voronoi extremality & modular-curve Sczech tower `modular_tower.py`, exact characteristic-$0$ symbolic rational-function verification `symbolic_tower.py`, Pollack–Stevens overconvergent $p$-adic lifting & non-abelian Darmon Stark–Heegner points `overconvergent_sczech.py`, overconvergent Eisenstein Sczech cocycles & projected Gross–Stark $p$-units `overconvergent_eisenstein_gs.py`, first-order weight-$(2+\varepsilon)$ overconvergent cocycles & unprojected Gross–Stark $p$-units `weight_deformed_gross_stark.py`, all-orders weight-deformed Sczech Hida families, Greenberg–Stevens $\mathcal{L}$-invariants, second-order Eisenstein–cuspidal coupling & exact Manin–Zagier period polynomials of Ramanujan's $\Delta$ `weight_deformed_hida_families.py`, and classical ECDLP barrier closures).
- [`paper0_conic_sections/`](paper0_conic_sections/): Self-contained standard-library verification scripts and certified JSON censuses for **Paper 0** (genus-two trace reconstruction, exceptional scales, `secp256k1` support/scale counts, and signed fiber experiments) with `SHA256SUMS` (**14** files).
- [`results/`](results/): **34** deterministic SHA-256-certified JSON artifacts with [`SHA256SUMS`](results/SHA256SUMS) (**48** certified datasets total across both manifests).
- [`scripts/`](scripts/): Deterministic audit runners (`audit_*.py`, supporting `--dry-run`) and publication figure generators (`generate_paper{2,3,4,5,6,7}_figure*.py`, `generate_fig10_overconvergent_sczech.py`, `generate_fig11_gross_stark.py`, `generate_fig12_weight_deformed_gs.py`, `generate_fig13_sczech_hida.py`, writing directly into `../preprints/XX-.../figures/` for **Figures 1–13**).
- [`tests/`](tests/): **67** automated regression and mathematical verification tests (`test_all.py`, `test_higher_rank_sczech.py`, `test_modular_tower.py`, `test_overconvergent_sczech.py`, `test_overconvergent_eisenstein_gs.py`, `test_weight_deformed_gross_stark.py`, `test_weight_deformed_hida_families.py`).

## Quickstart

From `python/`:

```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"

# End-to-end verification (48 checksums + Paper 0 census + 6 CLI suites + Papers 07–11 live audits)
./reproduce.sh

# Full 67-test pytest suite
pytest -v

# Regenerate Paper 11 publication figure (Figure 13)
python3 scripts/generate_fig13_sczech_hida.py

# Run standalone Paper 11 deterministic audit (dry-run preserves checksums & checks SHA256SUMS)
python3 scripts/audit_paper11.py --dry-run
```
