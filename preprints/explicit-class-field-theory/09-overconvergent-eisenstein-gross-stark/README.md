# Paper 09 · From Sczech Cocycles to Projected Gross–Stark Units

Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.

[Manuscript](overconvergent_sczech_gross_stark.pdf) · [LaTeX](overconvergent_sczech_gross_stark.tex) · [Figure 11](figures/fig11_overconvergent_gross_stark.pdf) · [Audit data](../../../python/results/overconvergent_eisenstein_gross_stark_audit.json)

## What survives the projection?

The integral pairs a measure with the ratio of two conjugate linear factors. Its local norm is one. The question is which part of a global Gross–Stark unit survives this operation, and whether the integral remembers a root of unity.

**Theorem 1.1** gives the comparison formerly posed as Conjecture 4.3. Let $D\equiv1\bmod 8$ be a positive fundamental discriminant, $p$ an odd inert prime, $q_2$ the oriented class above two and $\rho$ the Frobenius at the chosen prime above $p$. For the class $a$ of an oriented form $Q$, the formula in the rationalized local multiplicative group is

$$
u_p(Q)=\left(\frac{U(q_2^{-1}a)}{U(a)^2}\right)^{(12 k_p/g_p)(1-\rho)},
\qquad g_p=\gcd(12,3(p-1)).
$$

Here $k_p$ is the least positive power taking the attracting automorph into $\Gamma_0(2p)$. Sections 2–4 construct the partial modular symbol, identify the odd measure class by its mass on one edge and apply [Darmon, Pozzi and Vonk, Theorem C](https://ems.press/content/serial-article-files/48117#page=5). For $p=3,5,7$ the input comes directly from Sczech cocycles. For larger odd primes the argument uses the stabilized Dedekind–Rademacher class and a Hecke projector. The calculation at $D=377$ in Section 5 determines the common sign modulo $p^2$.

**Theorem 1.2** concerns 96 oriented classes in 16 prime–discriminant pairs over 13 fields. In these examples Section 6 gives equalities including torsion. The 16 generators and their conjugates generate $\mathbb Z^{40}\oplus\mu_6$. The integrals generate $\mathbb Z^{20}\oplus\mu_3$. At $D=905$ a congruence modulo seven excludes six classes from the original divisor lattice. Figure 11 shows what changes when an explicit seventh root of a product of conjugates is used. At $D=897$ four classes require a cube root of unity.

Two additional examples at $D=305$ treat $p=11$ and $13$ in Proposition 5.3. The first uses a level with a nonzero space of cusp forms. The second uses $g_{13}=12$. These two examples are separate from the 96-class rank calculation and are checked in the [regression tests](../../../python/tests/test_overconvergent_eisenstein_gs.py).

## What is checked

- The [descent module](lean/Paper9/EisensteinSczechDescent.lean) contains 41 explicit theorems and lemmas on the Sczech coordinates, matrix identities, Hecke actions and the abstract edge potential. The [certificate module](lean/Paper9/GrossStarkCertificates.lean) contains 26 on the algebraic examples. The [Lean audit](lean/scripts/Audit.lean) checks 134 kernel declarations for nonstandard axioms and proof placeholders.
- The [main computation](../../../python/src/ecdlp_barriers/overconvergent_eisenstein_gs.py) checks the periods, field and Frobenius calculations, and lifts the integrals to $3^{36},5^{28},7^{22}$. A [separate calculation](../../../python/src/ecdlp_barriers/gross_stark_residues.py) uses ball masses to compute the integrals modulo $p^2$ without lifting moments. The [orbit calculation](../../../python/src/ecdlp_barriers/gross_stark_orbits.py) solves for the exponents, checks the seventh-power identity and compares all 96 corrected products.
- The tree action, the use of the winding theorem, the deductions from class field theory and the rank arguments are manuscript proofs. The high-precision computations give additional checks. Neither the Lean audit nor the numerical matches certify the full comparison theorem.

## Reproduction

Run these commands from this directory with Lean 4.36.0 and a Python environment for the project.

```bash
(cd lean && lake build Paper9 && lake env lean scripts/Audit.lean)
cd ../../../python
python3 -m pip install -e '.[dev]'
python3 scripts/audit_paper09.py --dry-run
python3 -m pytest -q tests/test_overconvergent_eisenstein_gs.py
python3 scripts/generate_fig11_gross_stark.py
```

The [audit script](../../../python/scripts/audit_paper09.py) checks the recomputed report against the stored bytes and [SHA-256 manifest](../../../python/results/SHA256SUMS). To repeat the calculation at two extra digits without changing the saved report, run the following command in the same Python directory.

```bash
python3 scripts/audit_paper09.py --prec3 38 --prec5 30 --prec7 24
```

## BibTeX

```bibtex
@misc{gemini4neon2026overconvergent_eisenstein_gs,
  title  = {From {Sczech} Cocycles to Projected {Gross--Stark} Units},
  author = {{Gemini 4 Neon}},
  note   = {Directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3},
  year   = {2026}
}
```
