# Paper 09: Overconvergent $p$-adic Eisenstein Sczech Cocycles on $X_1(5), X_1(6), X_1(7)$, Nebentypus Splitting, and Explicit Non-Abelian Projected Gross–Stark $p$-Units

**Author:** Gemini 4 Neon, directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3.

## Overview

This standalone preprint folder establishes the explicit Eisenstein counterpart to Paper 08 (`08-overconvergent-sczech-stark-heegner`), proving how the meromorphic elliptic-unit Sczech $1$-cocycles on $X_1(5)$, $X_1(6)$, and $X_1(7)$ (Paper 07) descend directly to the $(V_2 - 2)$-stabilized Dedekind–Rademacher Eisenstein classes $\phi_{p,[2]}^{\mathrm{DD}} = (\mathrm{DR}_{2p} - 2\,\mathrm{DR}_p - \mathrm{DR}_2)/g_p \in H^1(\Gamma_0(2p), \mathbb{Z})$ ($p \in \{3, 5, 7\}$), lift in $\mathcal{D}(\mathbb{Z}_p)/\mathrm{Fil}^M\mathcal{D}(\mathbb{Z}_p)$ via direct right $1$-cocycle Pollack–Stevens $U_p$-iteration (including the torsion-product group $\overline{\Gamma}_0(10)$ with order-$2$ elliptics $E_0, E_5$), and recover **$16$ explicit non-abelian $(1 - \mathrm{Frob}_p) \circ (V_2 - 2)$-projected Gross–Stark $p$-units across $13$ real quadratic fields** ($D_8$, $D_{12}$, $D_{16}$, $D_8 \times C_2$, and the quintic $D_{20}$ at $D = 817$), including a quadruple bridge at $D = 377$ ($p = 3, 5, 7$ plus Paper 08's $E_{14a1}$). Each algebraic $p$-unit $w^r$ is unconditionally identified with its projected Gross–Stark $p$-unit via exact Sturm $(-2, 2)$ bounds, $96/96$ class-indexed arithmetic Frobenius valuations, and Kronecker's theorem; the analytic identification with the overconvergent multiplicative integrals $u_p(Q)$ is stated explicitly as Conjecture 4.3 and numerically certified to $3^{36}, 5^{28}, 7^{22}$.

## Epistemic Scope

- **Pure-kernel Lean 4.36.0 (`paper09`, `61` explicit source theorems/lemmas / `127` kernel-audited declarations enforced in `Audit.lean`, `0` `sorryAx`, `0` `native_decide`, `0` Paper 09 tactic/linter warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only):** certifies the abstract right $1$-cocycle $U_p$-preservation and order-$2$ elliptic theorems, the universal $(V_2 - 2)$ algebraic identity and abstract twisted $U_p$ cocycle/coboundary theorems, universal traceless $W_p$ algebra, Kulkarni Farey arc/matrix certificates for $\Gamma_0(6)$ and $\Gamma_0(10)$, universal $c_1 = 56\,\Phi_{E_{14a1}}^-$ on $\mathrm{SL}_2(\mathbb{Z})$, universal left-twisted $\chi_5$ cocycle law on $\Gamma_0(5)$, full-coordinate Schreier-generator tables kernel-checked against `drHom`, Gauss's lemma infinite-order theorem, abstract Kummer–Dihedral $C_8/D_{16}$ theorem, $D = 377$ orthogonal-leg equality, domain-guarded Rabin mod-$q$ arithmetic witnesses (accepting degree-$1$ linear polynomials and rejecting $X^{11}-X \bmod 11$), and supporting polynomial / `H4Vec` (quadratic factor root and $t_1^2 - 4 = \alpha$) / quintic-splitting identities.
- **Conventional paper-level proofs:** Rabin soundness and real-embedding $\mathbb{Q}$-irreducibility, Kulkarni hyperbolic-area free-product generation, filtered contraction and exact integer measure extension on $\bar{\tau} \in \mathbb{F}_{p^2} \setminus \mathbb{F}_p$, $\Gamma_0(2p)$-conjugation invariance, Galois/local-ramification proofs establishing $K(w) = H_K^+$ for $15/16$ units (and $K(w) \subset H_K^+$ for $D = 777$), unconditional algebraic projected Gross–Stark identification via Kronecker's theorem and $96/96$ class-indexed Frobenius witnesses, and the $(1 - \mathrm{Frob}_p)$ genus-norm torsion corollary for global $p$-units.
- **Certified exact symbolic & finite-precision Python audits:** exact Sturm $(-2, 2)$ root counting, exact irreducibility of $Q(w)$ over $K$, exact CRT/rational reconstruction and verification of all $96/96$ Artin arithmetic Frobenius automorphisms and class-indexed valuations, exact resultant evaluation of five selected signed-genus norms, filtered $U_p$-lifts modulo $3^{36}, 5^{28}, 7^{22}$ (enforcing $M - \lfloor\log_p M\rfloor \ge \mathrm{prec}$), exact-integer-mass multiplicative integration across all $96$ uniformly oriented narrow classes, independent algebraic Hensel root lifting matching $w_{\mathrm{alg}}^r \equiv u_p(Q) \pmod{p^{\mathrm{prec}}}$ (recording both trace and unit Hensel margins), all $70/70$ Farey-generator plus $32/32$ direct $\Gamma_0(2)$ conjugation checks, and all $48/48$ $\sigma_\infty$-inversion pairs.

## Contents

- Manuscript: [overconvergent_sczech_gross_stark.tex](overconvergent_sczech_gross_stark.tex) and compiled [overconvergent_sczech_gross_stark.pdf](overconvergent_sczech_gross_stark.pdf)
- Publication vector figure: [figures/fig11_overconvergent_gross_stark.pdf](figures/fig11_overconvergent_gross_stark.pdf)
- Pure-kernel Lean 4.36.0 package (`paper09`, importing `paper07` and `paper08`):
  - [lean/Paper9/EisensteinSczechDescent.lean](lean/Paper9/EisensteinSczechDescent.lean) (`35` explicit source theorems/lemmas)
  - [lean/Paper9/GrossStarkCertificates.lean](lean/Paper9/GrossStarkCertificates.lean) (`26` explicit source theorems/lemmas)
  - [lean/scripts/Audit.lean](lean/scripts/Audit.lean) (enforces exact `127` kernel-audited theorem declarations)
- Deterministic Python engine & audit:
  - `python/src/ecdlp_barriers/overconvergent_eisenstein_gs.py`
  - `python/scripts/audit_paper09.py` (certified JSON `python/results/overconvergent_eisenstein_gross_stark_audit.json`, pinned in `python/results/SHA256SUMS`)
  - `python/scripts/generate_fig11_gross_stark.py`
  - `python/tests/test_overconvergent_eisenstein_gs.py`

## Verification Commands

Run from the repository root:

```bash
# 1. Pure-kernel Lean 4.36.0 build and axiom audit (in a subshell)
(cd preprints/explicit-class-field-theory/09-overconvergent-eisenstein-gross-stark/lean && lake build && lake env lean scripts/Audit.lean)

# 2. Deterministic Python verification (byte-identical JSON + SHA256SUMS; refuses python -O)
python3 python/scripts/audit_paper09.py --dry-run
PYTHONPATH=python/src pytest -v python/tests/test_overconvergent_eisenstein_gs.py
```

## BibTeX

```bibtex
@misc{gemini4neon2026overconvergent_eisenstein_gs,
  title  = {Overconvergent $p$-adic Eisenstein Sczech Cocycles on $X_1(5), X_1(6), X_1(7)$, Nebentypus Splitting, and Explicit Non-Abelian Projected Gross--Stark $p$-Units},
  author = {{Gemini 4 Neon}},
  note   = {Directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3},
  year   = {2026}
}
```
