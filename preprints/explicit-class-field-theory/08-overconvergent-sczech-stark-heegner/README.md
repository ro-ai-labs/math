# [Overconvergent $p$-adic Elliptic-Unit Sczech Cocycles, Exact $\mathcal{L}$-Invariants, and Non-Abelian Darmon Stark–Heegner Points](overconvergent_sczech_stark_heegner.pdf)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Manuscript:** [Compiled PDF (14 pages, 0 warnings)](overconvergent_sczech_stark_heegner.pdf) · [LaTeX source](overconvergent_sczech_stark_heegner.tex) · [Figure 10](figures/fig10_overconvergent_stark_heegner.pdf)

## Abstract

We lift the meromorphic elliptic-unit Sczech $1$-cocycles constructed on the modular-curve tower $X_1(N)$ in Paper 07 into $p$-adic overconvergent modular symbols in the sense of Pollack–Stevens, and use the resulting harmonic measures on $\mathbb{P}^1(\mathbb{Q}_p)$ to compute exact Mazur–Tate–Teitelbaum $\mathcal{L}$-invariants and explicit non-abelian Darmon Stark–Heegner points on $E_{14a1}$ ($p = 7$) and $E_{11a1}$ ($p = 11$). First, we prove an exact $\Gamma_0(22) \to \Gamma_0(11)$ corestriction trace descent from the genus-$1$ $X_1(11)$ Sczech symbol $u_{22}$ directly to the primitive odd Manin symbol $u_{11}$ on $\Gamma_0(11)$ (with unit trace factor $3 + a_2(E_{11a1}) = 1$), present projectively torsion-free Kulkarni Farey symbols for $\Gamma_0(11)$ and $\Gamma_0(14)$, and lift both symbols in the Pollack–Stevens integral-moment approximation modules $\mathcal{F}_0(M) = \mathcal{D}_0^0(\mathbb{Z}_p)/\mathrm{Fil}^{M}\mathcal{D}_0^0(\mathbb{Z}_p)$ ($M = 21$ at $p = 7$, $M = 19$ at $p = 11$) to $\mathbb{Z}_p$-integral measures, with $\Gamma_0(N_0)$ harmonic invariance on $\mathbb{P}^1(\mathbb{Q}_p) = \mathbb{Z}_p \sqcup W_p(\mathbb{Z}_p)$ spot-checked on explicit generators via traceless Atkin–Lehner involutions $W_7, W_{11}$. Second, twisted $p$-adic $L$-derivatives recover $\mathcal{L}_7(E_{14a1})$ mod $7^{18}$ across three quadratic twists and $\mathcal{L}_{11}(E_{11a1})$ mod $11^{16}$ via an odd quartic character over $\mathbb{Z}_{11}[i]$, alongside exact order-$2$ zeros at three rank-$1$ exceptional-zero twists. Third, definite-ratio Darmon integration using fundamental Pell units locates $17$ exact algebraic points in $E(H_D^+)$ ($2$ genus-field points, $10$ non-abelian $D_8$ quartic points, and $5$ non-abelian $D_{12}$ sextic points, including $4$ collinear trace-zero $S_3$ cubics on $E_{11a1}$ and orthogonal splitting of $D = 545 = 5 \cdot 109$), corroborated mod $7^{15}$ and $11^{13}$ together with a narrow-class inversion-orbit census across $\mathrm{Cl}^+(D) \cong \mathbb{Z}/6\mathbb{Z}$. All supporting arithmetic certificates (polynomial, resultant, monic-cubic substitution, reduced-$\beta_0$, finite-field order, and universal two-prime order-incompatibility identities) are verified inside the pure Lean 4.36.0 kernel (`0 sorryAx`, standard axioms only, zero `native_decide`), with analytic, Galois-theoretic, class-field, and Hensel-reduction deductions proved on paper.

## Verification & Scope Boundary

### Lean 4 (`v4.36.0`)
Isolated Lake package in [`lean/`](lean/) (`paper08`, importing `Paper7.ModularCurveTower` from `paper07` via path dependency and sharing `../../../../.lake/packages`), with **two** zero-`sorry`, pure-kernel, standard-axioms-only proof modules (`36` explicit source `theorem` declarations compiling to **`120` kernel-audited theorem declarations**, audited via `scripts/Audit.lean` with `0 sorryAx`, strictly `[propext, Classical.choice, Quot.sound]`, zero `native_decide`):
- `Paper8.FareyAndDescent` (`16` explicit source theorems): canonical projection compatibility between `lifts22Of11` and `Paper7.projP1_22` across all `360` valid Paper 07 states, exact $\Gamma_0(22) \to \Gamma_0(11)$ corestriction trace descent from `Paper7.u22` to `u11`, Farey unimodularity/determinant/level/endpoint-reversal certificates for $\Gamma_0(11)$ and $\Gamma_0(14)$, traceless Atkin–Lehner matrix identities and conjugation divisibility for $W_7, W_{11}$, and universal Pollack–Stevens rational-function associativity, $t = -z$ intertwining, and Cauchy-kernel identities over any field.
- `Paper8.StarkHeegnerCertificates` (`20` explicit source theorems): universal two-prime order incompatibility criterion, universal mod-$q$ no-rational-root criteria over $\mathbb{Q}$, exact $5 \times 5$ Sylvester determinant formula, universal $D_8$ non-square norm criterion, conditional Weierstrass implication, exact curve identities, discriminants, resultants, irreducibility, supporting polynomial substitutions into the $4$ monic cubics of discriminant $D$, supporting reduced-$\beta_0$ polynomial/norm/congruence arithmetic certificates, hardened finite-field order verifier (`ℓ ∈ witnessPrimeList`, `rx, ry < ℓ`, `1 ≤ ord < 64`, plus `false_order_64_rejected` regression test), primality and exact modular inverse verification for all $11$ witness primes, all $34$ finite-field checks, and the $17/17$ arithmetic order-incompatibility theorem.

**Epistemic boundary:** Lean formally certifies the supporting arithmetic certificates and algebraic/polynomial/matrix/rational-function identities listed above. Kulkarni hyperbolic-area free-group generation, measure-theoretic harmonic extension, Galois-closure and narrow Hilbert class-field unramifiedness deductions, and Hensel lifting plus elliptic-curve good-reduction injectivity (connecting `ecAddMod` to $E(\mathbb{F}_\ell)$ and infinite order in $E(\mathbb{Q}(P))$) are proved on paper. The Pollack–Stevens lifts in $\mathcal{F}_0(21)$ / $\mathcal{F}_0(19)$, $6$ harmonic-invariance spot-checks, Mazur–Tate–Teitelbaum $\mathcal{L}$-invariant agreements mod $7^{18}$ / $11^{16}$, finite-precision $p$-adic recognitions of the $17$ points mod $7^{15}$ / $11^{13}$, and narrow-class inversion-orbit census across $\mathrm{Cl}^+(D) \cong \mathbb{Z}/6\mathbb{Z}$ (verifying actual reduced-form inverse-class pairs) are certified deterministically in pure Python outside Lean.

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

### Python Audit, Figure & Automated Tests
```bash
PYTHONPATH=../../python/src python3 ../../python/scripts/audit_paper08.py
PYTHONPATH=../../python/src python3 ../../python/scripts/generate_fig10_overconvergent_sczech.py
PYTHONPATH=../../python/src python3 -m pytest -v ../../python/tests/test_overconvergent_sczech.py
```

## Citation

```bibtex
@misc{Neon2026OverconvergentSczech,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Overconvergent $p$-adic Elliptic-Unit Sczech Cocycles, Exact $\mathcal{L}$-Invariants, and Non-Abelian Darmon Stark--Heegner Points},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/explicit-class-field-theory/08-overconvergent-sczech-stark-heegner}}
}
```
