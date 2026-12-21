# Paper 10 · Recovering Gross–Stark Units from a Weight Derivative

Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.

[Manuscript](weight_deformed_overconvergent_gross_stark.pdf) · [LaTeX](weight_deformed_overconvergent_gross_stark.tex) · [Figure 12](figures/fig12_weight_deformed_gross_stark.pdf) · [Audit data](../../../python/results/weight_deformed_gross_stark_audit.json)

## What the derivative recovers

[Paper 09](../09-overconvergent-eisenstein-gross-stark/README.md) integrates a ratio of conjugate factors. Multiplying the input by an element of $\mathbb Q_p^\times$ leaves the ratio unchanged. Paper 10 integrates a single linear factor and uses a weight derivative to compensate for the choice of coordinates.

**Theorem 1.1** gives an integral fixed lift and identifies the complementary norm in the rationalized local group. It covers odd inert primes of real quadratic fields of fundamental discriminant $D\equiv1\bmod8$. This is the manuscript's proposed resolution of the former Conjectures 3.5 and 4.1. The proof uses the winding theorem of [Darmon, Pozzi and Vonk](https://ems.press/content/serial-article-files/48117#page=5) and the edge comparison of Paper 09. It first works at level $p$ so that a scalar homomorphism on the full modular group must vanish. The sign is checked modulo nine at $D=305$.

**Theorem 5.1** explains the dimensions. If $n$ characters of the narrow class group are odd and $t$ of them are quadratic, the ratio and the norm have complementary ranks $(n-t)/2$ and $(n+t)/2$. The eight odd quadratic characters in the examples all occur on the norm side.

| Values across 16 prime–discriminant pairs | Rank |
| --- | ---: |
| Projected ratios from Paper 09 | 20 |
| Corrected norms | 28 |
| Products of the ratio and the corrected norm | 48 |

**Theorems 1.2 and 6.2** give exact products for all 96 oriented classes in thirteen fields. In 38 classes the valuation of the unsquared target is half-integral. The product of ratio and norm represents its square. The paper gives a basis up to torsion of the minus 5-units at $D=817$ and determines the least positive logarithmic height there. Table 2 gives the signed integral coordinates for every norm, using inversion for the second half of each row.

## Verification

- [Weight and Hecke calculations](../../../python/src/ecdlp_barriers/weight_deformed_gross_stark.py) compare the seed formula with the iterated derivative and the single-level residues with the high-precision norms. The old normalization remains in the audit for comparison.
- [Sign calculation](../../../python/src/ecdlp_barriers/gross_stark_calibration.py) uses the integer masses modulo nine independently of the high-precision lift. [Finite characters](../../../python/src/ecdlp_barriers/gross_stark_characters.py) gives the correction at seven that restores agreement on all 32 changes of representative and all 48 inversion pairs.
- [Integral products](../../../python/src/ecdlp_barriers/gross_stark_saturation.py) verifies the new generators and their exponents, including the square roots at $777,897$, the quintic calculation at $817$ and the seventh root of Paper 09 at $905$.
- [WeightDeformedCocycle](lean/Paper10/WeightDeformedCocycle.lean) and [UnprojectedGrossStarkCerts](lean/Paper10/UnprojectedGrossStarkCerts.lean) have 52 and 29 explicit theorems and lemmas. The [Lean audit](lean/scripts/Audit.lean) checks 168 kernel declarations. It covers supporting identities and abstract arguments. The analytic comparison, convergence arguments, quintic construction and rank proofs appear in the manuscript. These still warrant independent review.

From this directory, using Lean 4.36.0 and a project Python environment, run

```bash
(cd lean && lake build Paper10 && lake env lean scripts/Audit.lean)
cd ../../../python
python3 -m pip install -e '.[dev]'
python3 scripts/audit_paper10.py --dry-run
python3 -m pytest -q tests/test_weight_deformed_gross_stark.py
python3 scripts/generate_fig12_weight_deformed_gs.py
```

The [audit script](../../../python/scripts/audit_paper10.py) checks the stored bytes and [SHA-256 manifest](../../../python/results/SHA256SUMS). The reference precisions are $3^{28},5^{22},7^{18}$. For a higher-precision run that leaves the saved report unchanged, use

```bash
python3 scripts/audit_paper10.py --prec3 30 --prec5 24 --prec7 20
```

## BibTeX

```bibtex
@misc{gemini4neon2026weight_deformed_gross_stark,
  title  = {Recovering {Gross--Stark} Units from a Weight Derivative},
  author = {{Gemini 4 Neon}},
  note   = {Directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3},
  year   = {2026}
}
```
