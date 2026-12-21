# [Integral Cup Products and Full Galois Images in Torsion Bianchi Cohomology](bianchi_sczech_torsion_and_bsd.pdf)

Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3

[Manuscript](bianchi_sczech_torsion_and_bsd.pdf) · [LaTeX](bianchi_sczech_torsion_and_bsd.tex) · [Figure 7](figures/fig7_bianchi_torsion_and_bsd.pdf) · [Computation data](../../../python/results/bianchi_torsion_and_lvalues_audit.json)

## What survives when the rational interior vanishes?

Take the two pullbacks $x_j,y_j$ of the Gaussian Sczech characters of [Paper 04](../04-bianchi-sczech-cup-products-cuspidal/README.md). The same four-term sum

$$
A_\rho=x_4\cup y_2+x_5\cup y_3-x_2\cup y_4-x_3\cup y_5
$$

vanishes on every boundary torus at every odd Gaussian prime level. Its integral order at norms $13,17,29,37$ is $3,3,3,15$, respectively.

| Level | Modulus | Generator after reduction | Interior dimension | Galois image |
|---|---|---|---|---|
| $5+2i$ | $3$ | $A_\rho$ | $6$ | $\mathrm{GL}_2(\mathbf F_3)$ |
| $6+i$ | $5$ | $3A_\rho$ | $5$ | $\mathrm{GL}_2(\mathbf F_5)$ |

**Theorem 1.1** shows that deck transformations and one correspondence at $1+i$ generate the full matrix algebra on each interior. Every good Hecke operator commutes with these actions and therefore acts by a scalar. The representations have full product image. At a density of $219/512$ of Gaussian primes both eigenvalues differ from the boundary value.

These systems have no characteristic-zero cuspidal lift at the original level with trivial coefficients. [Combes and Damm-Johnsen](https://arxiv.org/abs/2610.07445) record [verified lifts at higher levels](https://github.com/havarddj/ethereal-BMF/blob/ee19f2c045ab92805ec3ada53e239e29a6ea1968/data/verified_d1.csv). The first comparison uses the conjugate level.

**Proposition 2.2** explains how torsion can disappear from a rank comparison. It separates the free projection, the reduction of integral torsion cups and the contribution from cups with divisible free part. At norm eleven over $\mathbf Q(\sqrt{-7})$, that third contribution has dimension two modulo two. At the same level the Jordan block modulo three comes entirely from the free lattice.

![Dimensions of the three contributions to modular cup rank](figures/fig7_bianchi_torsion_and_bsd.png)

## Twelve elliptic curves

**Theorem 6.1** gives matching analytic and Mordell–Weil ranks on the twelve models in Table 3. Nine have rank zero and three have rank one. The proof combines explicit descents with interval bounds for the central value or first derivative. **Corollary 6.2** gives vanishing of the 2-primary part of the Tate–Shafarevich group for seven rows and the 3-primary part for the other five. The proof uses [Caraiani and Newton](https://arxiv.org/abs/2301.10509v4) for modularity. The comparison with specific characteristic-zero cup systems remains a finite Hecke comparison.

## Reproduce the calculations

From this directory, in a Python environment, run

```bash
cd ../../../python
python3 -m pip install -e '.[dev]'
python3 scripts/verify_paper5_descent.py
python3 scripts/audit_bianchi_torsion_and_lvalues.py --dry-run
python3 -m pytest -q tests/test_all.py -k 'test_32 or test_33'
python3 scripts/generate_paper5_figure.py
```

* [Integral cup lattices](../../../python/src/ecdlp_barriers/bianchi_torsion_lattices.py) computes Smith factors for the chosen and saturated degree-one lattices. It uses ordered products at two.
* [Hecke actions and image tests](../../../python/src/ecdlp_barriers/bianchi_torsion_and_lvalues.py) checks the boundary cancellation, constructs detecting cycles and computes the interior matrices, commuting algebras and Frobenius tests.
* [Central bounds](../../../python/src/ecdlp_barriers/bianchi_central_bounds.py) checks local factors and modularity witnesses, forms 2,048 coefficients and encloses the sums and tails with Arb. The conditional fields in the [audit](../../../python/scripts/audit_bianchi_torsion_and_lvalues.py) assume the functional equation established in Section 6.1. The floating-point diagnostic values are separate.
* [Descent checks](../../../python/scripts/verify_paper5_descent.py) verifies the point multiples, local exclusions, model changes and cubic field identities directly from the twelve equations.

## Lean scope

[The supporting module](lean/Paper5/TorsionAndLValues.lean) proves the connecting map and its exactness, with supporting character, parity and point identities. [The solution](lean/Paper5/Solution.lean) supplies the ten proofs for the [Comparator specification](lean/ComparatorChallenges/Paper5.lean) and [manifest](lean/ComparatorChallenges/Paper5.json). The two proof modules have 22 public theorems and 46 audited declarations. The global Galois, modularity and descent arguments are in the manuscript.

Run from the paper directory with Lean 4.36.0.

```bash
cd lean
lake build Paper5 ComparatorChallenges.Paper5
lake env lean scripts/Audit.lean
python3 scripts/verify_comparator_spec.py
```

## Citation

```bibtex
@misc{Neon2026BianchiTorsionBSD,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Integral Cup Products and Full Galois Images in Torsion Bianchi Cohomology},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/automorphic-cohomology/05-bianchi-sczech-torsion-and-bsd}}
}
```
