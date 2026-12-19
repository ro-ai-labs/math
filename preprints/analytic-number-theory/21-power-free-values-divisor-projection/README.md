# Paper 21 — Power-Free Values of Polynomials and Binary Forms via Balanced Polarization and Reciprocal Projection

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3, directed by Mihai Cvasnievschi.  
*(No human coauthor is claimed; any future submission to a venue requiring human authorship would be prepared separately by a human author.)*

## Summary of Main Unconditional Theorems

For any separable integer polynomial $f(n)$ ($r=1$) or separable binary form $F(s,t)$ ($r=2$) whose irreducible factors over $\mathbb{Q}$ all have degree $\le d$ ($d \ge 5$), under the threshold
$$4 r k \;\ge\; d + \frac{5}{4}(\log d)^2 + 6$$
or any small-$k$ pair $5 \le d \le d_r(k)$ in the exact 1,598-case table ($k = 2..20$: binary cubefree $d \le 10$, univariate $5$-free $d \le 9$, up to $k=20$ binary $d \le 127$ and univariate $d \le 59$):

1. **Theorem 1.1 (Arbitrary Separable Polynomials & Binary Forms):** Unconditional power-saving asymptotic for $k$-free values on $B_r(W) \cap \mathbb{Z}^r$, improving Browning (2011) / Lapkova–Xiao (2018) ($k \ge \frac{3d+1}{4}$) by $3\times$, Xiao (2017) ($k > \frac{7d}{18}$) by $> 3.1\times$, and Tomar's *conditional* Dec 2026 v3 threshold ($k \ge (4 - 2\sqrt{3} + o(1))d \approx 0.5359 d$, `hexagon:2612.01221v3`) by $> 2.14\times$.
2. **Theorem 1.2 (Prime Arguments $f(q)$ & Prime Pairs $F(q_1, q_2)$):** Unconditional asymptotic with error $O_{f,k,B}(W^r / (\log W)^B)$ for every $B > 0$ at the exact same threshold, improving Browning (2011, 2013) and Reuss (2015) by $3\times$.
3. **Theorem 1.3 (Distinct $k$-Free Integers Represented by Binary Forms):** Unconditional power-saving asymptotic $\mathcal{R}_{F,k}(Z) = C_{F,k} Z^{2/D} + O_{F,k}(Z^{2/D-\eta'})$, improving Stewart–Xiao (*Rev. Mat. Iberoam.* 2021) from $k > \frac{7d_0}{18}$ to $k \ge \frac{d_0+6}{8} + \frac{5}{32}(\log d_0)^2$.
4. **Theorem 1.4 (Exact Sharpness):** Proves $4 k L_r(d,k) = d + \frac{5}{4}(\log d)^2 - (\log d)\log\log d + O(\log d)$ uniformly for $k \sim d/(4r)$ (and constant $6$ is the smallest integer additive constant valid for both $r=1,2$).

## Verification Commands

```bash
# 1. Hardened zero-float AST + SHA-256 + 1,598-case integer verifier (< 2s)
python3 -BO verify_paper21.py

# 2. Independent 128-bit Arb check reading Table 1 directly from the .tex source
PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -B check_power_free_arb.py

# 3. Independent complete-factorization sample check (no prime cutoff)
PYTHONPATH=/home/mihai/ai-labs/math/.pylibs python3 -B check_power_free_samples.py results/paper21_certificates.json

# 4. Zero-dependency Lean 4.36.0 formalization of all 12 universal theorems (-DwarningAsError=true, < 3s)
(cd lean && bash scripts/run_audit.sh)
```

- **Pinned JSON SHA-256:** `98b80bd8ef3b14ef9130993ab459027b95fac9241b55b1057e68268400bb502f` (`results/paper21_certificates.json`).
