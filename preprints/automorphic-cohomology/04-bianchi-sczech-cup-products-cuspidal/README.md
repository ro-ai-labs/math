# [Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi Cohomology and Direct Bar-Resolution Hecke Extraction](bianchi_sczech_cup_products_cuspidal.tex)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Manuscript:** [LaTeX source](bianchi_sczech_cup_products_cuspidal.tex)  
**Figure:** [`fig6_bianchi_sczech_cup_products.pdf`](figures/fig6_bianchi_sczech_cup_products.pdf)  
**Status:** Frozen (`v3.2.0`)

## Abstract

We prove an orbit-averaged Sczech transfer collapse theorem yielding zero-cuspidal-contamination pure-integer Eisenstein $1$-cocycle bases across all three Euclidean CM rings $\mathcal{O}_K \in \{\mathbb{Z}[\omega], \mathbb{Z}[i], \mathcal{O}_{-7}\}$. Taking antisymmetrized Alexander–Whitney cup products $\phi_a \smile \phi_b \in H^2(\Gamma_{\mathfrak{p}}, \mathbb{Z})$ on torsion-free Bianchi $3$-manifolds $\Gamma_{\mathfrak{p}} = (\Gamma(2) \cap \Gamma_0(\mathfrak{p}))/\{\pm I\}$, we prove a Rotation-Dilation Boundary Rank Dichotomy and a Central-Involution $L^* = +1$ Parity Selection Law, establish cuspidal $H^2_{\mathrm{cusp}}$ generation across 10 of 11 manifolds (with 100% cuspidal surjection on four), extract `24/24` exact Frobenius traces of non-base-change elliptic curves via a direct bar-resolution $2$-cocycle Hecke formula without Poincaré duality, and construct an exact unimodular Dwyer $\mathrm{UT}_4(\mathbb{Q})$ triple Massey basis for $H^2(S^3 \setminus 6_2^3, \mathbb{Z})$.

## Verification

### Lean 4 (`v4.36.0`)
Isolated Lake package in [`lean/`](lean/) (`paper04`, library `Paper4`, depending on Paper 03 via `[[require]] path = "../../03-universal-bianchi-sczech-cocycles/lean"`):
- [`lean/Paper4/BianchiCupProducts.lean`](lean/Paper4/BianchiCupProducts.lean) (`12` public theorems / `16` kernel declarations, importing `Paper3.UniversalSczech` for orbit-averaged transfer collapse, bar-resolution Hecke $2$-cocycles, rotation-dilation dichotomy, central-involution parity, Dwyer $\mathrm{UT}_4$ Massey algebra, and non-base-change elliptic-curve discriminants).

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

### Python Suite & Figure Regeneration
```bash
cd ../../python
./reproduce.sh
python3 scripts/audit_bianchi_cup_products.py --dry-run
python3 scripts/generate_paper4_figure.py
pytest -v -k "test_30 or test_31"
```

## Citation

```bibtex
@misc{Neon2026BianchiCupProducts,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi Cohomology and Direct Bar-Resolution Hecke Extraction},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/automorphic-cohomology/04-bianchi-sczech-cup-products-cuspidal}}
}
```
