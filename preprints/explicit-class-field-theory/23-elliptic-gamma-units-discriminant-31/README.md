# Paper 23 — Elliptic gamma units for a ray class field of the cubic field of discriminant −31

**Author:** Mihai Cvasnievschi  
**AI-assistance disclosure:** AI systems (OpenAI GPT Astra 6.3 and Gemini 4 Neon) assisted with symbolic and numerical calculations, manuscript drafting, and verification scripts; the author takes full responsibility for all proofs and claims.

This standalone paper proves an unconditional special-value and Artin-reciprocity case of the Bergeron–Charollois–García (BCG) conjecture for a narrow ray class field lying **outside** $K\mathbb{Q}^{\mathrm{ab}}$: the field $H = K(\sqrt{-2-\theta})$ of narrow conductor $\mathfrak{q}\infty$ over $K = \mathbb{Q}(\theta)$ ($\theta^3+\theta=1$, $d_K = -31$, $\mathfrak{q} = (2+\theta)$ of norm $11$), for **all** allowed auxiliary prime ideals $\mathfrak{a}$ of prime norm $p \nmid 66$ and both ray classes modulo $\mathfrak{q}\infty$.

## Files

- [`elliptic_gamma_units_discriminant_31.pdf`](elliptic_gamma_units_discriminant_31.pdf) · [`elliptic_gamma_units_discriminant_31.tex`](elliptic_gamma_units_discriminant_31.tex) — Complete self-contained manuscript.
- `src/verify_third_edge.py` — Exact integer verification of the four index-three lattice-cone triangles and comparison tables (Python stdlib only).
- `src/verify_sqpoly.py` — Exact integer verification of the six triangle Bernoulli defects, both corrected trace rows, $11$ paired terms, integral generator $\mathcal{O}_H = \mathbb{Z}[w]$, and polynomial gcd $X^2 - \theta X + \lambda$ modulo $(13, \theta-6)$ (Python stdlib only).
- `src/verify_short_bridge.py` — Exact integer verification of the four conductor-edge triangles connecting $D$ to $\mathcal{G}(T \pm 1/11)$ (Python stdlib only).
- `src/verify_square_loc.py` — 256-bit FLINT ball-arithmetic verification that $|V| > 1$ (explicit tail bound) and that all $10$ nontrivial second-trace identities match Theorem 6 across the $33$ fixed points to $< 10^{-58}$ (`python-flint`).
- `src/verify_auxiliary_signs.py` — Exact algebraic sign computation and complex-ball product check across all $11$ eligible prime ideals of norm $\le 47$ (including both ramified primes above $31$, `python-flint`).
- `src/verify_theorem4_matrix.py` — Complex-ball regression verification of Theorem 4's determinant and inverse matrix formulas at $n = 2, 3$ along the $z \mapsto -\bar z$ reflected contour (`python-flint`).
- `src/verify_paper23.py` — Master runner executing all $6$ verification scripts.

## Reproducing the Checks

```bash
PYTHONPATH=.pylibs python3 -B preprints/explicit-class-field-theory/23-elliptic-gamma-units-discriminant-31/src/verify_paper23.py
```

## Proof Scope and Verification Boundary

- The proofs rely externally on Felder–Varchenko (elliptic gamma conventions), Bergeron–Charollois–García (`arXiv:2311.04110v2`, Definition 2.3 and Section 2), and Rains (*Ann. of Math.* 2010, Corollary 4.2 and Eq. (4.3) for type-$A_{m-1}$ elliptic beta integrals).
- The analytic contour deformations, residue theorems, and type-$A$ integral evaluations are proved on paper and lie outside Lean formalization; the Python scripts provide independent integer and FLINT ball-arithmetic certificates for all finite cone tables, polynomial eliminations, size bounds, trace identities, Theorem 4 matrix checks, and signs through norm $47$.
