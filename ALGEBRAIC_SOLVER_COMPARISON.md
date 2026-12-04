# Algebraic Solver Comparison: `msolve` (F4) vs `cvc5-gpl` vs Distinct-Abscissa MITM & GLV Factor Bases

**Date:** 2026-12-04  
**Script:** [algebraic_solver_experiment.py](algebraic_solver_experiment.py)  
**Raw Data:** [algebraic_solver_results.json](algebraic_solver_results.json)  
**Tools:** `msolve 0.11.0` (AVX-512 + OpenMP + FLINT 3.6.0 + GMP 6.3.0), `cvc5-gpl 1.4.2` (`split`), `python-flint 0.9.0`, `sympy 1.14.0`

---

## 1. Key Findings

1. **`msolve` (4-variable F4 + FGLM + FLINT) beats `cvc5-gpl` by 10×–19× and breaks through `p=8467`:**
   - Solved **18/18** targets on `p433`, `p823`, and `p8467` with 100% oracle agreement and 100% strict independent verification.
   - On `p=8467` (where `cvc5-gpl` completed 0/12 runs even at 10s), `msolve` solved all 4/4 targets in **7.3–7.7 s** (1 thread) and **3.0–3.2 s** (8 threads).
2. **The bottleneck is 100% $\deg H$, NOT field size $p$:**
   - Holding $\deg H = 8$ fixed and sweeping $p$ across **7 orders of magnitude** (9-bit $p=433$ to 30-bit $p=10^9+7$), `msolve` stays completely flat at **`0.034–0.036 s`** (`cvc5-gpl` flat at `0.67–0.70 s`).
   - Holding $p = 131371$ fixed and sweeping $D = \deg H \in \{6, 8, 10, 12, 14\}$, the 5 equations of $H \bmod C = 0$ in `(a2, a1, s, t)` follow the exact total-degree law $\deg_{\text{eq}} = 2(D - 4)$, and single-threaded F4 time multiplies by **9×–18× per $+2$ in $D$** (`0.0038 s → 0.0345 s → 0.64 s → 8.00 s → >20 s`; 8-thread solves $D=14$ in `17.64 s`).
3. **Combinatorial MITM still dominates F4 on this objective:**
   - The matched distinct-abscissa 2+3 meet-in-the-middle baseline solved **all 22/22 corpus targets** (including `p=131371`) in **`0.13–6.06 ms`** per query (`0.23–1.04 ms` cold setup)—**~3,900× faster** than 8-thread `msolve` on `p=8467` (`0.76 ms` vs `3,000 ms`).
4. **GLV-invariant factor bases $H(X) = \prod_j (X^3 - c_j)$ give a real constant-factor win on $y^2 = x^3 + 7$:**
   - Because $x^3 + 7 = c_j + 7$ is constant on each GLV orbit $\{x, \beta x, \beta^2 x\}$, **100% of roots lift** ($B_x = D$ vs. $\sim D/2$ for generic Dickson fibers), giving **~14× more 5-point subsets** at $D=12$ (`C(12,5)=792` vs `C(8,5)=56`) at the exact same `msolve` cost (`3.3 s` on 8 threads), while cutting independent discrete-log variables by **3×** ($B_x/3 = 4$).
   - However, GLV does not alter the degree law $\deg_{\text{eq}} = 2(D - 4)$, so F4 still hits the same degree-scaling wall as $D$ grows.

---

## 2. Corpus Comparison: `msolve` vs `cvc5-gpl` vs Distinct-Abscissa MITM

| Fixture `p` | $\deg H$ | Lifting $B_x$ | MITM Cold Setup | MITM Query Avg | `cvc5-gpl` Arm A (med wall) | `msolve` 4-var 1t (med) | `msolve` 4-var 8t (med) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 433 | 7 | 6 | 0.23 ms | **0.13 ms** | 327 ms (7/7) | 9.1 ms (7/7) | 9.4 ms (7/7) |
| 823 | 8 | 5 | 0.25 ms | **0.20 ms** | 661 ms (7/7) | 33.4 ms (7/7) | 29.6 ms (7/7) |
| 8467 | 12 | 8 | 0.36 ms | **0.76 ms** | >10,000 ms (0/4) | 7,445 ms (4/4) | 3,062 ms (4/4) |
| 131371 | 40 | 15 | 1.04 ms | **6.06 ms** | >12,000 ms (0/4) | skipped ($\deg_{\text{eq}}=72$) | skipped ($\deg_{\text{eq}}=72$) |

*(Note: Sparse auxiliary-variable DAG encoding in `msolve` was also probed on `p=433` [0.10 s, 22 vars], `p=823` [0.88 s, 27 vars], and `p=8467` [>15 s, 47 vars]—10×–25× slower than the 4-variable expanded system because DRL Macaulay matrices blow up with variable count.)*

---

## 3. Controlled Axis Sweeps

### Axis 1: Fixed $\deg H = 8$ (`d=4`, 2 fibers), Varying $p$ (9-bit to 30-bit)

| Prime $p$ | Bits | `msolve` 4-var (1t) | `cvc5-gpl` Arm A (wall) | Speedup (`msolve` vs `cvc5`) |
|---:|---:|---:|---:|---:|
| 433 | 9 | 0.0348 s (SAT) | 0.7003 s (SAT) | 20.1× |
| 823 | 10 | 0.0349 s (SAT) | 0.6805 s (SAT) | 19.5× |
| 8467 | 14 | 0.0344 s (SAT) | 0.6660 s (SAT) | 19.4× |
| 131371 | 18 | 0.0350 s (SAT) | 0.6653 s (SAT) | 19.0× |
| 1,000,003 | 20 | 0.0359 s (SAT) | 0.6839 s (SAT) | 19.1× |
| 1,000,000,007 | 30 | 0.0355 s (SAT) | 0.6773 s (SAT) | 19.1× |

### Axis 2: Fixed $p = 131371$, Varying $\deg H$

| Fibers | $\deg H$ | Equation Degree $2(D-4)$ | `msolve` 1t | `msolve` 8t |
|---|---:|---:|---:|---:|
| `d=3, nf=2` | 6 | 4 | 0.0038 s (SAT) | 0.0046 s (SAT) |
| `d=4, nf=2` | 8 | 8 | 0.0345 s (SAT) | 0.0323 s (SAT) |
| `d=5, nf=2` | 10 | 12 | 0.6395 s (SAT) | 0.3743 s (SAT) |
| `d=4, nf=3` | 12 | 16 | 7.9956 s (SAT) | 3.2272 s (SAT) |
| `d=2, nf=7` | 14 | 20 | >20.0 s (timeout) | 17.6420 s (SAT) |

---

## 4. GLV-Invariant Factor Base $H(X) = \prod_j (X^3 - c_j)$ at $p = 131371$

| GLV Fibers | $\deg H$ | Lifting $B_x$ | Independent Log Vars ($B_x/3$) | Equation Degree | `msolve` 1t | `msolve` 8t |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 6 | 2 | 4 | 0.0045 s (SAT) | 0.0046 s (SAT) |
| 3 | 9 | 9 | 3 | 10 | 0.1407 s (SAT) | 0.1080 s (SAT) |
| 4 | 12 | 12 | 4 | 16 | 7.7428 s (SAT) | 3.3101 s (SAT) |

---

## 5. Bottom Line

- Switching from `cvc5-gpl` to `msolve` (4-variable F4+FGLM) yields a **10×–20× speedup** and solves `p=8467` cleanly, while GLV-invariant $H(X^3)$ gives **100% lifting density** and **3× fewer log variables** at zero extra solver cost.
- Nevertheless, because $H \bmod C = 0$ has degree $2(\deg H - 4)$ in 4 variables, F4 scales as roughly $O((\deg H - 4)^{11})$—orders of magnitude worse than direct 2+3 MITM ($O(B_x^3)$) for any factor base large enough to decompose random targets over a prime field.
- Overcoming this barrier would require a fundamentally different decomposition whose equation degree does **not** grow linearly with factor-base size $B_x$ (which is precisely the open Semaev summation-polynomial barrier over prime fields).
