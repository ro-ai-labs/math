# [Global Extremality for Gaussian Elliptic Reciprocity and the Modular-Curve Sczech Cocycle Tower](modular_curve_reciprocity_tower.pdf)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Manuscript:** [Compiled PDF (15 pages, 0 warnings)](modular_curve_reciprocity_tower.pdf) · [LaTeX source](modular_curve_reciprocity_tower.tex) · [Figure 9](figures/fig9_modular_tower_and_voronoi.pdf)

## Two double zeros and two Mordell–Weil bases

[Research note](companions/two_rank_twists.pdf) · [LaTeX source](companions/two_rank_twists.tex)

The odd modular symbols single out two quadratic twists. The note verifies both known ranks from the equations, independently of any general rank conjecture.

| Twist | Rational group | Second derivative at the center |
| --- | --- | --- |
| 14a1 by $-23$ | $\mathbb Z^2\oplus\mathbb Z/2$ | $6.169271768586<L''(1)<6.169271768587$ |
| 11a1 by $-47$ | $\mathbb Z^2$ | $5.797629005086<L''(1)<5.797629005087$ |

[Proposition 1](companions/two_rank_twists.pdf#page=1) proves the central zeros by Manin relations. [Theorems 2 and 3](companions/two_rank_twists.pdf#page=3) give bases modulo torsion and trivial 2-primary Tate–Shafarevich groups. [Proposition 4](companions/two_rank_twists.pdf#page=7) bounds each refined BSD quotient within $10^{-22}$ of one. This interval leaves exact equality and odd-primary vanishing unresolved. The arguments are on paper with Python checks, outside the Lean package.

Run from this directory with Python 3 and python-flint 0.9.0. The first and third checks use only the standard library.

~~~bash
python3 -IBO companions/verify_rank_two_twists.py
python3 -BO companions/two_rank_analytic.py
python3 -IBO companions/verify_twist_saturation.py
python3 -BO companions/verify_twist_quotients.py
~~~

## Abstract

We establish two structural theorems for meromorphic elliptic-unit Sczech $1$-cocycles, with all algebraic, convex-geometric, group-cohomological, Manin-symbol, congruence, and operator-identity deductions formally certified from embedded exact generator tables inside the pure Lean 4 kernel (`0 sorryAx`, standard axioms only, zero `native_decide`), while all $1{,}848$ modular-curve generator entries are independently verified in exact characteristic-$0$ function-field arithmetic ($\mathbb{Q}(s)$, $\mathbb{Q}(t)$, $\mathbb{Q}(d)$, and $\mathbb{Q}(X)[Y]/(Y^2 + Y - X^3 + X^2)$) with zero modular interpolation and all Gaussian lookup tables are independently derived directly from $E_{-4} : Y^2 = 4X^3 - 4X$ over $\mathbb{Q}(i)$. First, for the Gaussian elliptic-unit reciprocity symbol $\mathcal{K}_+(a, c)$ attached to $y^2 = x^3 - x$, we prove integrality $\mathcal{K}_+(a, c) \in \mathbb{Z}$ and the asymptotically sharp global bound $|\mathcal{K}_+(a, c)| < \sqrt{\mathrm{N}(c)}/2$ for every primary modulus $c \equiv 1 \pmod{2(1+i)}$, via a $45$-disk Voronoi diamond covering certified by a $30$-cell rational binary space partition; this yields unique single-residue mod-$p$ lifting for all split primes $p \equiv 1 \pmod 4$. Second, we lift the Sczech $1$-cocycle to the universal elliptic curve over $X_1(N)$ ($N = 5, 6, 7, 11$), prove universal mod-$5$ and mod-$7$ cusp-collision congruences across all of $\mathrm{SL}_2(\mathbb{Z})$, and prove exact $\mathbb{P}^1(\mathbb{Z}/2N\mathbb{Z})$ Manin-symbol factorizations generating the primitive odd modular symbols $\Phi_{E_{14a1}}^-$ on $\Gamma_0(14)$ and $\Phi_{E_{11a1}}^-$ on $\Gamma_0(22)$ from genus-$1$ $X_1(11) \cong E_{11a3}$, corroborated at $50$ working digits (with certified Deligne tail bounds) against Birch–Stevens twisted $L$-values and by finite-field $L(f, 1) \neq 0$ selection evidence through $N = 37$.

## Verification & Scope Boundary

### Lean 4 (`v4.36.0`)
Isolated Lake package in [`lean/`](lean/) (`paper07`, importing `Paper3.UniversalSczech` from `paper03` via path dependency and sharing `../../../../.lake/packages`), with **seven** zero-`sorry`, pure-kernel, standard-axioms-only proof modules (`295` unannotated / `297` total public top-level theorems and lemmas, **`3,075` kernel-audited theorem declarations**, audited via `scripts/Audit.lean` with `0 sorryAx`, strictly `[propext, Classical.choice, Quot.sound]`, zero `native_decide`):
- `Paper7.GaussianTables`, `Paper7.GaussianCocycle`, `Paper7.GaussianVoronoi`, `Paper7.GaussianExtremality`
- `Paper7.SL2ZCocycle`, `Paper7.ModularCurveTower`, `Paper7.OperatorCertificates`

**Epistemic boundary:** Lean formally certifies all cocycle laws, Paper 03 bridges (`matCusp_unipotent_eq_paper3_shift`, instantiating Paper 03's generic zero-sum $G_2^*$ cancellation via `tower_g2_star_cancellation`), the $45$-disk/$30$-cell Voronoi covering, strong-induction Gaussian integrality/extremality/unique lifting, mod-$5$/mod-$7$ congruences, universal Manin factorizations, complete Schreier coset transversals ($24$ and $36$ cosets), parabolic cusp conjugations & exact minimal positive widths, Atkin–Lehner defining divisibilities & matrix conjugations $W_Q \gamma = \gamma' W_Q$, all $1{,}980$ Hecke double-coset identities, Birch–Stevens lift & Euler-criterion Kronecker certificates, and the ring/integer arithmetic identities of Theorem 3.3 **from the explicitly embedded exact generator tables**. Deriving all $1{,}848$ modular-curve generator entries (including $\sum_e r(e) = 0$) from the elliptic-curve Weierstrass/Tate formulas is verified independently in exact characteristic-$0$ function-field arithmetic by `symbolic_tower.py` (genuinely zero modular interpolation, directly matching every embedded table in `ModularCurveTower.lean`), which also independently derives all Gaussian $E_{-4}$ lookup tables and $27$ initial states `st11` directly over $\mathbb{Q}(i)$ (matching `GaussianTables.lean` and `GaussianExtremality.lean`), alongside the extended $\mathrm{N}(c) \le 1{,}000$ Gaussian census, $50$-working-digit `mpmath` $L$-value integrations, and finite-field $\mathbb{F}_{100003}$ sampling checks.

```bash
cd lean
lake build Paper7
lake env lean scripts/Audit.lean
```

### Python Audit, Exact Symbolic Verifier, Figure, & Tests (standard library + `sympy` + `mpmath` + `matplotlib`)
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
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower}}
}
```
