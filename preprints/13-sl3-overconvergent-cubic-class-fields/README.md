# Paper 13: Computational Construction of Overconvergent $3$-Adic $2$-Cocycles for Congruence Subgroups of $\mathrm{SL}_3(\mathbb{Z})$ and Explicit Quadratic and Cyclic-Quartic Class Fields of Non-Galois Cubic Fields

**Attribution:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3
*(Project directed by Mihai Cvasnievschi, who takes responsibility for the submission and archive; AI systems assisted in mathematical derivation, code implementation, Lean 4 formalization, and referee audit.)*

## Overview

This isolated directory contains the revised manuscript, standalone Lean 4.36.0 formalization of elementary algebraic identities, reproducible C+OpenMP and Python source code, characteristic-zero spectral verifier, and immutable reference data for Paper 13.

### Core Computational and Algebraic Results
1. **Exact Characteristic-Zero Cohomology Spectra (`verify_spectra.py`):**
   - For $\Gamma_0'(11) \cap \Gamma_0''(3)$ ($\chi_{-11}$ over $\mathbb{Q}$): $280$ face orbits ($247$ surviving, $4$ with $3 \mid |\mathrm{Stab}|$), $\operatorname{rank}(D_1, D_2) = (157, 79)$, $\dim H^2 = 11$, $\operatorname{rank}(T_0) = 3$, $\dim \ker(T_0) = 8$, $\dim(\ker(U_3'' - 1) \cap \ker(T_0)) = 1$, $\operatorname{rank}[T_0; T_0 U_3''] = 4$.
   - For $\Gamma_0'(13) \cap \Gamma_0''(3)$ ($\chi_4$ over $\mathbb{Q}(i)$): $374$ face orbits ($335$ surviving, $8$ with $3 \mid |\mathrm{Stab}|$), $\operatorname{rank}(D_1, D_2) = (213, 108)$, $\dim H^2 = 14$, $\operatorname{rank}(T_0) = 4$, $\dim \ker(T_0) = 10$, $\dim(\ker(U_3'' - 1) \cap \ker(T_0)) = 1$, $\operatorname{rank}[T_0; T_0 U_3''] = 6$.
   - At both levels $\ker(T_0)$ is not $U_3''$-stable; the eigenline is characterized as the joint kernel.
2. **Quadratic CM Level `N = 11` ($\chi_{-11}$, Degree 6):**
   - Lifted to $M = 14$ ($D = 105$, working modulus $3^{24}$, $6$ block Gauss–Seidel sweeps + $20$ Krylov iterates) in $32.9\text{ s}$.
   - With empirical primitive normalization $\Phi_{11,3}^{\mathrm{prim}} = \frac{1}{2\cdot 339926}\Phi_{11,3}$ (clearing initial $\gcd = 2$ on sampled integral $2$-cycles to $\gcd = 1$), matches algebraic $3$-unit logarithms to $12$--$13$ ternary digits across $D = 469, 733, 1300$ (full norm-$+1$ unit pairs, factor $\pm 1/2$) and $D = 1264 = 2^2\cdot 316$ (evaluated on the squared totally positive subgroup of index $4$ inside $\mathcal{O}_{316,1}^\times$, factor $+2$).
   - Synthesizes all four irreducible palindromic degree-$6$ primitive polynomials ($\mathrm{LC} = 27$, exact trace root count $3$ in $(-2, 2)$).
3. **Quartic CM Level `N = 13` ($\chi_4$, $\mathbb{Z}_3[i]$-Valued, Degree 12):**
   - Lifted to $M = 14$ ($D = 105$, $\approx 19.6\text{ GB}$ RAM for the $111{,}358$ complex orbit blocks) in $220.0\text{ s}$ via Restarted $3$-Adic Krylov Iterative Refinement ($v_E : 4 \to 10 \to 16 \to 22 \pmod{3^{24}}$; filtered-quotient boundary defect $\min_d (v_d(\delta^2\Phi) + d) = 11$).
   - Normalized by $\frac{8(6+i)}{C_{13}}$ ($\gcd = 1$ on $16$ explicit $\mathbb{Z}[i]$ $2$-cycles) and divided by the empirical common level-$13$ Gaussian prime factor $\varpi_{13} = 2 - 3i$, it agrees conformally to $11$--$13$ ternary digits on both $\operatorname{Re}$ and $\operatorname{Im}$ across $D = 11401$, prime $D = 11821$, and index-$7$ ring-class $D = 11221 = 7^2 \cdot 229$.
   - A field-agnostic uniform common-box search (`--uniform-blind`: $2$ rotations $\{1, 1+i\} \bmod \mathbb{Z}[i]^\times \times 44$ signed divisor pairs, $12{,}672$ non-degenerate lattices per field) recovers exact irreducible palindromic degree-$12$ polynomials symbolically certified inside $H_{13}$ via exact $\alpha \gamma^2 - T^2 + 4 = 0$ over $\mathbb{Q}$, including simpler pure $3$-units with denominator-ideal norms $3^{15}$ on prime $D = 11821$ ($u_{11821} = -v^{-2}\tau(v)^5$) and $3^3 = 27$ on $D = 11221$ ($v_{\mathrm{old}} = -v_{\mathrm{fund}}/\tau(v_{\mathrm{fund}})$, $u_{11221} = \tau(v_{\mathrm{fund}})/v_{\mathrm{fund}}$, conformal factor $-1$ on $\mathcal{L}_-(v_{\mathrm{fund}})$).

## Verification & Reproducibility

Tested on Linux `x86_64` (16 CPU cores, 47 GiB RAM) with Python 3.10.12, NumPy 1.21.5, SymPy 1.9, GCC 11.4.0, and Lean 4.36.0 (pinned Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

### 1. Build the C+OpenMP Shared Library
```bash
gcc -O3 -fopenmp -shared -fPIC -o src/libsl3_fast_mod3k.so src/sl3_fast_mod3k.c
```

### 2. Standalone Lean 4 Audit (44 Theorems, Automated Rejecting Existence + Coverage + Axiom Check)
```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```
Lean formalizes the elementary ring, group, signature, polynomial, Gaussian-pair, and finite modular arithmetic identities (`Paper13/*.lean`). It does not formalize cellular cohomology, analytic $L$-functions, $3$-adic distributions, LLL, or global class-field identifications.

### 3. Fast Exact Symbolic Verification & Immutable Reference Match (~10 s)
```bash
python3 verify_paper13.py
```
To run the full field-agnostic uniform common-box quartic blind search across all three $N = 13$ fields (~3 min):
```bash
python3 verify_paper13.py --uniform-blind
```

### 4. Exact Characteristic-Zero Spectral Verification (~80 s warm / ~190 s cold)
```bash
python3 verify_spectra.py
```

### 5. Full From-Scratch Rebuild of Overconvergent Lifts and Torus Integrals
```bash
python3 src/sl3_p3_N11_M14_fast.py 14
python3 src/sl3_p3_N11_M14_blind_synth.py 14
python3 src/sl3_p3_N13_chi4_lift.py 14
python3 src/sl3_p3_N13_chi4_eval_deg12.py 14
```
Note: `sl3_p3_N13_chi4_lift.py 14` requires $\approx 19.6\text{ GB}$ RAM for the $111{,}358$ complex orbit blocks; all missing caches and LU factorizations are automatically built from scratch if not present (warm lift timings: $32.9\text{ s}$ at $N = 11$, $220.0\text{ s}$ at $N = 13$; cold builds add $\approx 110$--$140\text{ s}$ for the universal $\Gamma_0''(3)$ transfer and $15\text{ s}$ for the $1870 \times 1870$ LU factorization).
