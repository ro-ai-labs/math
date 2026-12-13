# [Global Extremality for Gaussian Elliptic Reciprocity and the Modular-Curve Sczech Cocycle Tower](modular_curve_reciprocity_tower.tex)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Manuscript:** [LaTeX source](modular_curve_reciprocity_tower.tex) · [Figure 9](figures/fig9_modular_tower_and_voronoi.pdf)

## Abstract

We establish two structural theorems for meromorphic elliptic-unit Sczech $1$-cocycles, each certified end-to-end inside the pure Lean 4 kernel (`0 sorryAx`, standard axioms only, zero `native_decide`). First, for the Gaussian elliptic-unit reciprocity symbol $\mathcal{K}_+(a, c)$ attached to $y^2 = x^3 - x$, we prove integrality $\mathcal{K}_+(a, c) \in \mathbb{Z}$ and the sharp global extremality bound $|\mathcal{K}_+(a, c)| < \sqrt{\mathrm{N}(c)}/2$ for every primary modulus $c \equiv 1 \pmod{2(1+i)}$, via a $45$-disk Voronoi diamond covering certified by a $30$-leaf rational binary space partition, yielding unique single-residue mod-$p$ lifting for all split primes $p \equiv 1 \pmod 4$. Second, we lift the Sczech $1$-cocycle to the universal elliptic curve over the modular-curve tower $X_1(N)$ ($N = 5, 6, 7, 11$), prove universal mod-$5$ and mod-$7$ cusp-collision congruences across all of $\mathrm{SL}_2(\mathbb{Z})$, and prove exact $\mathbb{P}^1(\mathbb{Z}/2N\mathbb{Z})$ Manin-symbol factorizations generating the primitive odd modular symbols $\Phi_{E_{14a1}}^-$ on $\Gamma_0(14)$ and $\Phi_{E_{11a1}}^-$ on $\Gamma_0(22)$ from genus-$1$ $X_1(11) \cong E_{11a3}$, corroborated to $30$ decimal digits against Birch–Stevens twisted $L$-values and finite-field $L(f, 1) \neq 0$ selection through $N = 37$.

## Verification

### Lean 4 (`v4.36.0`)
Isolated Lake package in [`lean/`](lean/) (`paper07`, importing `paper03` via path dependency and sharing `../../../.lake/packages`), with six zero-`sorry`, pure-kernel, standard-axioms-only proof modules (`270` public top-level theorems and lemmas / `2,976` kernel-audited theorem declarations, audited via `scripts/Audit.lean` with `0 sorryAx` and `0` nonstandard axioms including zero `native_decide`): `Paper7.GaussianTables`, `Paper7.GaussianCocycle`, `Paper7.GaussianVoronoi`, `Paper7.GaussianExtremality`, `Paper7.SL2ZCocycle`, `Paper7.ModularCurveTower`.

```bash
cd lean
lake build Paper7
lake env lean scripts/Audit.lean
```

### Python Audit, Figure, & Tests (standard library + `mpmath` + `matplotlib`)
```bash
PYTHONPATH=../../python/src python3 ../../python/scripts/audit_paper07.py
PYTHONPATH=../../python/src python3 ../../python/scripts/generate_paper7_figure.py
PYTHONPATH=../../python/src python3 -m pytest -v ../../python/tests/test_modular_tower.py
```

## Citation

```bibtex
@misc{Neon2026ModularCurveTower,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Global Extremality for Gaussian Elliptic Reciprocity and the Modular-Curve Sczech Cocycle Tower},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/07-modular-curve-reciprocity-tower}}
}
```
