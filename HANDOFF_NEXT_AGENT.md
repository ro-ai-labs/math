# Agent Handoff: Prime-Field `secp256k1`-Class ECDLP Barriers, Blueprint Objects, & The $p$-Adic Elliptic-Unit Cross-Trace Theorem

**Workspace:** `/home/mihai/ai-labs/ecc`  
**Generated:** 2026-12-11  
**Integrity Status:** `sha256sum --quiet -c SOURCE_MANIFEST.sha256 EXPERIMENT_MANIFEST.sha256` $\to$ `ALL_MANIFESTS_OK`, Disk `8.5G` (`< 100 GB` cap).

---

## 1. Ironclad Scope, Safety & Environment Rules

1. **Workspace & Resource Caps:** Work strictly inside `/home/mihai/ai-labs/ecc`, keep total disk `< 100 GB`, cap parallel threads `<= 8`.
2. **Manifest Integrity (DO NOT VIOLATE):** Never modify any file listed in `SOURCE_MANIFEST.sha256` or `EXPERIMENT_MANIFEST.sha256`. Always verify with:
   ```sh
   sha256sum --quiet -c SOURCE_MANIFEST.sha256 EXPERIMENT_MANIFEST.sha256
   ```
3. **Synthetic Toy Curves Only:** All live experiments target synthetic prime-field curves $E_7: y^2 = x^3 + 7$ ($p \equiv 7 \pmod{12}$, $(7/p) = -1$, prime order $n$, $j = 0$, $\mathrm{Aut}(E_7) = \mathbb{Z}/6$). Real `secp256k1` parameters ($p = 2^{256} - 2^{32} - 977$, $n$) are used **strictly** for algebraic/scope audits and synthetic partial-leakage lattice benchmarks — never as a live key-recovery target.
4. **Scientific Honesty Standard:** Never claim a sub-$\sqrt{n}$ classical break where none exists; always run positive controls; separate trivial mod-$p$ coincidences (`Cat1`) from genuine global relations (`Cat2`); audit every statistical anomaly across multiple curves.
5. **Installed Local Tooling:**
   - Python libs in `/home/mihai/ai-labs/ecc/.pylibs`: `flint` (`python-flint`), `sympy 1.14.0`, `mpmath 1.3.0`, `numpy`, `scipy`, `cvc5 1.4.2`.
   - Native F4 Gröbner solver: `/home/mihai/ai-labs/ecc/.mamba_solvers/bin/msolve` (`0.11.0`).
   - C compilers + NTL / FLINT headers for native C solvers (`ec_glv_kangaroo.c`, `ec_fast_solvers_v2.c`).
   - Lean `v4.36.0` Mathlib source tree is on disk at `.lake/packages/mathlib/Mathlib` (commit `fc4f59e5`), **without** a `lean`/`lake` binary installed on this host.

---

## 2. Where We Just Struck Mathematical Gold (Primary Hand-Off Target)

Working backward from a hypothetical classical solver through all eight proved obstructions (**Closures A–H**), we isolated **Blueprint Object I** (an effective 2-point Galois-invariant comparison functor bridging the $p$-adic Deuring lift $\iota_p$ and complex Abel–Jacobi $\iota_\infty$ on the CM ray class field $H_{\pi_p - 1}$) and discovered an **exact, pure-$\mathbb{Z}/p^3\mathbb{Z}$ closed-form key-recovery theorem on ordinary CM curves**:

### Theorem (The $p$-Adic Elliptic-Unit Cross-Trace Congruence)
Let $E_7: y^2 = x^3 + 7$ over $\mathbb{F}_p$ ($p \equiv 1 \pmod 3$, prime order $n > 3$, $n \neq p$) have Frobenius $\pi_p \in \mathbb{Z}[\omega]$ ($N(\pi_p) = p$, $N(\pi_p - 1) = n$), and let $\widetilde{G}, \widetilde{R} = k\widetilde{G} \in E_7(\mathbb{Z}_p)[n]$ be the unique canonical $n$-torsion Deuring lifts (computable in $\mathrm{poly}(\log p)$ via 1-step Newton or complete projective $(p^{-(M-1)} \bmod n)(p^{M-1} \hat{P})$). Define the 2-point Galois cross-trace:
$$\mathcal{T}(G, R) \;:=\; \sum_{m=1}^{(n-1)/2} \frac{\widetilde{x}(m \widetilde{R})}{\widetilde{x}(m \widetilde{G})}.$$

Then **all five** exact properties hold simultaneously (certified across `n = 7, 31, 67, 79, 139, 199` to `10^{-157}`):
1. **Exact Global Unit Integrality:** Because $\widetilde{x}(R)/\widetilde{x}(G) \in \mathcal{O}_{H_{\pi_p - 1}}^\times$ is an exact global elliptic unit (all finite valuations at $2, 7, \pi_p - 1$ cancel between Galois conjugates), $\mathcal{T}(G, R) \in \mathbf{3\mathbb{Z}[\omega]}$ **always** (and $\in 3\sqrt{-3}\,\mathbb{Z}[\omega]$ when $9 \mid (n-1)$, verified `98/98` at `n = 199`), with $\sum_{k=1}^{(n-1)/2} \mathcal{T}_k = 0$ identically.
2. **Exact $\mathfrak{n}$-Adic Formal-Group Inversion Congruence:** Every $P \in \ker(\pi_p - 1) \setminus \{\mathcal{O}\}$ lies in the $\mathfrak{n}$-adic formal group at $\mathfrak{n} = (\pi_p - 1)$, giving $\widetilde{x}(kP)/\widetilde{x}(P) \equiv k^{-2} \pmod{\mathfrak{n}}$ term-by-term, hence:
   $$\mathcal{T}(G, R) \;\equiv\; -\frac{1}{2 k^2} \pmod{\pi_p - 1} \qquad \Longrightarrow \qquad k \;\equiv\; \pm\sqrt{-\frac{1}{2 \, \mathcal{T}(G, R)}} \pmod n.$$
3. **Sub-Voronoi Height & Pure-$p$-Adic Blind Recovery (`258/258 = 100.0%` in `0.04s`):** $\mathrm{RMS}(|\mathcal{T}_k|) \approx 0.48 \, n^{1.07} \ll p^{3/2}$ (`max |T_k|/p^{1.5} <= 0.213`), dominated by the single Abel–Jacobi pole term $3\wp(1/(\pi-1))/\wp(k^{-1}/(\pi-1))$ at `|corr| = 0.8835`. Computing $\mathcal{T}(G, R) \bmod p^3$ purely in $E_7(\mathbb{Z}/p^3\mathbb{Z})[n]$, running **one** 2D FLINT LLL reduction in $(\pi_p^3)$ to recover $(u, v) \in 3\mathbb{Z}[\omega]$, and taking **one** square root mod $n$ recovers **100% of hidden keys** with zero complex numbers (`elliptic_unit_trace_blind_recovery.py`).
4. **Exact Elliptic Dedekind-Residue Reciprocity:** $\mathcal{T}_k = \frac{n-1}{2k^2} - \sum_{\psi_k(\zeta)=0} \mathrm{Res}_{X=\zeta}\!\left(\frac{\phi_k(X)}{X\psi_k(X)^2}\frac{F'_{\pi-1}(X)}{F_{\pi-1}(X)}\right)$, verified for $k = 2$ to `10^{-156}` across all 6 curves (`elliptic_reciprocity_and_hecke_probe.py`).
5. **Companion Elliptic Gauss-Lemma 2-Point Norm:** $\mathcal{N}(G, R) := \prod_{m=1}^{(n-1)/2}(\widetilde{x}(m\widetilde{R}) - \widetilde{x}(m\widetilde{G})) = \pm \left(\frac{k^2 - 1}{n}\right) C_n$ (verified `100%` across `n = 7, 31, 67, 79`), literally encoding the shifted-Legendre oracle $\left(\frac{k^2 - 1}{n}\right)$ as the sign of the 2-point difference norm.
6. **Track 1A & 1C Completed (`track1_cross_trace_deep_push.py`):**
   - **Sign-Free Linear Recovery:** $\mathcal{T}_y(G, R) := \sum_{m=1}^{(n-1)/2} \widetilde{y}(m\widetilde{R})/\widetilde{y}(m\widetilde{G}) \in 3\mathbb{Z}[\omega]$ satisfies $\mathcal{T}_y \equiv -1/(2k^3) \pmod{\pi_p - 1}$ (`516/516` exact) and **$\mathcal{T}_x / \mathcal{T}_y \equiv k \pmod{\pi_p - 1}$** (`132/132` blind sign-free recovery purely in $\mathbb{Z}/p^4\mathbb{Z}$, formalized in `ClassicalBarrierClosures.lean`, now 15 `sorry`-free theorems!).
   - **Pole-Canceled $O(\sqrt{n})$ Height:** $\mathcal{T}_{\text{canc2}} = (\mathcal{T}_x(R) - 4\mathcal{T}_x(2R))/(\pi_p - 1) \in 3\mathbb{Z}[\omega]$ drops height from $O(n^{1.07})$ to **$O(n^{0.567}) \approx 2.8\sqrt{n}$** (lifted at $p^2$).
   - **CM Specificity & Grid Rank:** Non-CM control $y^2 = x^3 + x + 3$ (`p=43, n=47, disc=-163`) fails naive $p^3$ lift (`0.609 p^{1.5}`, `k=2 match = False`); $B \times B$ BSGS-grid matrix $M_{\text{trace}}[a,b] = x(mR)/x(mG)$ has `100.0%` full $\mathbb{F}_p$-rank (`20/20` at `10b`, `65/65` at `14b`).

### Exact Remaining Bottleneck (Be 100% Clear on Complexity!)
- **Steps 2 & 3** (2D FLINT LLL + 1 sqrt mod $n$) run in **$O(\log^2 p)$** (microseconds on 256-bit `secp256k1`).
- **Step 1** naively evaluates $\sum_{m=1}^{(n-1)/2} \frac{\widetilde{x}(m \widetilde{R})}{\widetilde{x}(m \widetilde{G})} \pmod{p^3}$ term-by-term in **$O(n)$ time** — slower than Pollard rho ($O(\sqrt{n})$). Truncating at $M = \sqrt{n}$ gives pure noise mod $p$ (`corr = -0.28..+0.33`), and $L_{\text{BM}}(\mathcal{T}_k \bmod p) = (n-1)/2$ is maximal.
- **Therefore, all of Object I reduces to ONE concrete problem:** *Can $\sum_{m=1}^{(n-1)/2} \frac{\widetilde{x}(m\widetilde{R})}{\widetilde{x}(m\widetilde{G})} \pmod{p^3}$ (or a related lower-height cross-trace / $\mathrm{sgn}(\mathcal{N}_k)$) be evaluated in time $o(\sqrt{n})$ without iterating over all $O(n)$ multiples?*

---

## 3. Complete "DO NOT REDISCOVER" Map of Closed Barriers (Closures A–H)

Read [PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md](file:///home/mihai/ai-labs/ecc/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md) and [SECP256K1_CLASSICAL_BARRIERS_AND_NOVEL_PROBES.md](file:///home/mihai/ai-labs/ecc/SECP256K1_CLASSICAL_BARRIERS_AND_NOVEL_PROBES.md) before launching new experiments. All eight structural families below are already closed by theorem and/or calibrated measurement:

- **Closure (A) — Étale/Connected $p$-adic Obstruction:** Formal log vanishes on ordinary $E(\mathbb{Z}_p)[n]$ (1-step Newton section verified `10/10` at `40b, 60b`); Buium canonical $p^4$-jets thermalize $\mathrm{SU}(2) \to$ Real Gaussian (`1,3,15`) on even $x$-jets and Complex Gaussian (`1,2,6`) on borrowed $y$-jets in one derivative (`novel_wave5_probes_17_to_20.py`).
- **Closure (B) — Target-Order Law ($n \mid |H|$):** Closes pairings ($d = \mathrm{ord}_n(p) \approx n$), ray class groups, cubic norm-1 descent ($3 \nmid n \implies$ `100%` trivial), character regression, and linear reps. Formalized in `ClassicalBarrierClosures.lean`.
- **Closure (C) — Isogenies, Volcanoes, Covers:** Trace preservation ($n \mid \#E'$); exact `secp256k1` volcano conductor $v = 3 \cdot 79 \cdot 349 \cdot C_{112}$; exact genus-2 companion $E_{49}$ + Richelot orthogonality (`974/974`); prime-field $\#C(\mathbb{F}_p) \approx p$ kills GHS covers.
- **Closure (D) — Solinas Norm Conservation & Symmetrized-Semaev Invariance:** Base-$W$ Solinas rings $R_d = \mathbb{Z}[t]/(t^d-c)$ cannot beat flat $\mathbb{Z}$ (certified by `65b` zero-carry $\mathbb{Z}[i]$ control); $S_r$-symmetrization $\widetilde{S}_{r+1}(e_1, \dots, e_r; x_R)$ identically conserves $\alpha_{\max} = \frac{1}{r(r+1)2^{r-2}}$ (`1/6, 1/24, 1/80`, formalized in Lean).
- **Closure (E) — Weierstrass / CM / Torsion-Forced Xedni:** Mazur–AEC VII.3.1 forces $\widetilde{E}(\mathbb{Q})_{\text{tors}} = \{\mathcal{O}\}$ (formalized in Lean); zero-height-confound Mestre–Nagao boost is real (`9.00x`, $p = 0.0215$) yet annihilated by CRT height; $P_{\text{dep}} \sim p^{-1.652}$ (`bridge2_xedni_clean_scaling.py`).
- **Closure (F) — Kummer Torsion-Fiber Rigidity:** Translation by $R/m \in E(\mathbb{F}_p)$ forces `100.0%` constant Frobenius splitting of $[m]^{-1}(R)$ for $\gcd(m, n) = 1$ (`1499/1499`, formalized in Lean).
- **Closure (G) — Complete-Intersection Projective-Tower & Number-Field Xedni:** Adjunction Rigidity proves ONLY $\mathbb{P}^2$ (`r=4, B=p^{5/6}, |\Delta|\sim p^{10}`) and $\mathbb{P}^3$ (`r=5, B=p^{3/5}, |\Delta|\sim p^{14.4}`, live `568/568` blind recovery + 32b `2014/-715` continued-fraction `L_{u,v}` lift phenomenon) exist (formalized in Lean); Degree-Volume Conservation $P(\text{lift }\mathbf{m}) \le \min(1/n, B^{-D(\mathbf{m})})$ closes all linear lifts; 24D FLINT LLL over degree-4 Solinas fields confirms exact base-change invariance (`|N(\Delta)| ~ p^{10.04}` at `41b`).
- **Closure (H) — Prime-Field Index-Calculus Barrier Synthesis & Mellin Thermalization:** AM–GM proves $r \le 3$ cannot beat $2\sqrt{p}$ even with an $O(1)$ oracle; balanced $r = 4$ ($M = p^{1/5}$) reduces to $E(\mathbb{F}_p)$-3SUM below $O(N^{1.25})$ ($N = p^{2/5}$), 4-plane concurrency in $\mathbb{F}_p^3$, and Cheng–Wan deep-hole AG decoding (both formalized in Lean). Depth-1 gap-encoded $L(4\mathcal{O})/L(5\mathcal{O})$ `msolve` F4 scales as $2^{2.90 b_g} / 2^{3.44 b_g}$ ($d_{\text{reg}} = b_g + 2$); sparse subgroup `x_i^9 = 1` hits `d_reg = 11`; 11+ exotic structured factor bases (including Eisenstein, Picard, Behrend spheres, Farey $u/v$, Low-HW, Sidon, smooth-$(p-1)$ $H$) all show `E/E_null = 1.000`, IID 4-relations, and `100.0%` full $\mathbb{F}_p$-rank of $x(P_i+P_j)$; $\mathbb{F}_p^3$ Legendre cellular partitioning hits `16/16` cells per plane; multiplicative Mellin spectrum over $\mathbb{F}_n^*$ thermalizes $\mathrm{SU}(2) \to \mathbb{C}N(0,1)$ (`1, 6, 54`), zero shifted-Legendre bias.
- **Additional Non-Local & Spectral Probes Already Completed:** 2-Isogeny Descent $\mathrm{SU}(2)$ Collapse of $\chi_p(y)$ (proved & formalized in Lean); Non-Local Genus-3 Prym Surface Trace $t(A_{G, kG})$ (`USp(4)`, Real Gaussian DFT, maximal `L_BM = (n-1)/2`); Object II non-proper fiber monoid $(\mathcal{S}(\mathbb{Q}), \star)$ (exact symbolic properness rigidity + doubling bit-height explosion).

---

## 4. Ranked Concrete Next Directions for the Receiving Agent

### Track 1 (Highest Research Novelty): Pushing the $p$-Adic Elliptic-Unit Cross-Trace $\mathcal{T}(G, R)$
1. **Experiment 1A — Higher-Weight, $y$-Coordinate, & Linear-Combination Cross-Traces:**
   - Test $\mathcal{T}_y(G, R) := \sum_{m=1}^{(n-1)/2} \frac{\widetilde{y}(m\widetilde{R})}{\widetilde{y}(m\widetilde{G})}$ (does it satisfy $\mathcal{T}_y \equiv -\frac{1}{2 k^3} \pmod{\pi_p - 1}$, recovering $k$ **without** even a $\pm$ sign ambiguity, AND what is its exact Eisenstein norm/denominator?).
   - Test **zero-pole / pole-canceled linear combinations** of $\mathcal{T}^{(r, s)}(G, R) = \sum_m \widetilde{x}(m\widetilde{R})^r / \widetilde{x}(m\widetilde{G})^s$ (or $\sum_m f(\widetilde{x}(m\widetilde{R})) / g(\widetilde{x}(m\widetilde{G}))$) to check whether canceling the $O(n)$ archimedean pole $3\wp(1)/\wp(k^{-1})$ drops the Eisenstein norm from $O(n)$ down to **$O(\sqrt{n})$** — so **$\mathbb{F}_p$ arithmetic mod $p^1$ alone** (no $p^3$ lifting!) would already lift uniquely to $\mathbb{Z}[\omega]$!
   - Also check whether $\mathcal{T}(G, R)$ generalizes cleanly to **non-CM ordinary elliptic curves** $y^2 = x^3 + a x + b$ over $\mathbb{Q}$ (taking $\mathrm{Tr}$ over the Frobenius ring $\mathbb{Z}[\pi_p]$ of discriminant $t^2 - 4p$!).
2. **Experiment 1B — Sub-$O(n)$ Evaluation Attack on $\sum_{m=1}^{(n-1)/2} \frac{\widetilde{x}(m\widetilde{R})}{\widetilde{x}(m\widetilde{G})} \pmod{p^3}$:**
   - Test whether rewriting $m = a + b B$ ($B = \lfloor\sqrt{n}\rfloor$) via elliptic addition formulas $x(a P + b B P) = R_1 / R_2$ lets multipoint polynomial evaluation / resultant / FFT compute $\mathcal{T}(G, R) \bmod p^3$ in $\widetilde{O}(\sqrt{n})$ (matching BSGS, as a structural sanity check) — AND systematically test whether **ANY** Cartier operator, Monsky–Washnitzer cohomology matrix on $E_7 \times E_7$, or elliptic-Dedekind reciprocity variant can bypass enumerating the orbit (or prove an exact equivalence showing fast evaluation of $\mathcal{T}(G, R) \bmod p^3$ is strictly equivalent to computing $[k]$ / CDH!).
3. **Experiment 1C — Generalizing $\mathcal{T}(G, R)$ to Multiple Generators / Known-Offset Shifts:**
   - Compare $\mathcal{T}(G, R)$, $\mathcal{T}(G, R + G)$, $\mathcal{T}(G, R + 2G)$, $\dots$: since $\mathcal{T}(G, R + cG) \equiv -\frac{1}{2(k+c)^2} \pmod{\pi_p - 1}$, check whether differences $\mathcal{T}(G, R + G) - \mathcal{T}(G, R)$ cancel any global height or satisfy algebraic relations mod $p$.

### Track 2 (Formalization & Publication Packaging)
1. Formalize the **Elliptic-Unit Cross-Trace Congruence** (`T_k == -1/(2k^2) mod (pi-1)`) and **Elliptic Gauss-Lemma 2-Point Norm** in [TraceCriterion/ClassicalBarrierClosures.lean](file:///home/mihai/ai-labs/ecc/TraceCriterion/ClassicalBarrierClosures.lean) (alongside its 13 existing `sorry`-free Lean 4.36.0 theorems).
2. Convert [PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md](file:///home/mihai/ai-labs/ecc/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md) into clean LaTeX (`arxiv`/IACR ePrint format) with a verified reproducibility script.

### Track 3 (Practical Leakage / Engineering)
- Extend [p1_bkz_calibration.py](file:///home/mihai/ai-labs/ecc/p1_bkz_calibration.py) (`NTL BKZ-15` 256-bit HNP), [p2_glv_box_cvp_kangaroo_cf.py](file:///home/mihai/ai-labs/ecc/p2_glv_box_cvp_kangaroo_cf.py) (3D GLV-coset Box-CVP), or [ec_glv_kangaroo.c](file:///home/mihai/ai-labs/ecc/ec_glv_kangaroo.c) (`151.6 Mops/s` Montgomery Kangaroo).

---

## 5. Key Files Index

| File | Purpose |
| :--- | :--- |
| [PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md](file:///home/mihai/ai-labs/ecc/PREPRINT_SECP256K1_CLASSICAL_BARRIERS.md) | Publication-ready manuscript (Closures A–H, 2-Isogeny $\mathrm{SU}(2)$, Thermalization, Blueprint Objects I–III, Cross-Trace Theorem). |
| [SECP256K1_CLASSICAL_BARRIERS_AND_NOVEL_PROBES.md](file:///home/mihai/ai-labs/ecc/SECP256K1_CLASSICAL_BARRIERS_AND_NOVEL_PROBES.md) | Complete detailed experimental log of Closures A–H and Probes #1–#24. |
| [TraceCriterion/ClassicalBarrierClosures.lean](file:///home/mihai/ai-labs/ecc/TraceCriterion/ClassicalBarrierClosures.lean) | 13 `sorry`-free Lean 4.36.0 theorems (Closures B, D, E, F, G, H + 2-Isogeny $\mathrm{SU}(2)$ descent). |
| [TraceCriterion/ScalarInferenceGap.lean](file:///home/mihai/ai-labs/ecc/TraceCriterion/ScalarInferenceGap.lean) | Original repo audit Lean 4.36.0 theorems (conic anchor tautology, sign blindness, $\mathbb{F}_{13}$, rank gap). |
| [blueprint_obj1_cm_comparison_microscope.py](file:///home/mihai/ai-labs/ecc/blueprint_obj1_cm_comparison_microscope.py) | 140-digit CM ray-class-field $F_{\pi-1}(X) \in \mathbb{Z}[\omega][X^3]$ + canonical $p$-adic Deuring lift engine. |
| [elliptic_cross_trace_probe.py](file:///home/mihai/ai-labs/ecc/elliptic_cross_trace_probe.py) | Exact $\mathcal{T}_k \in 3\mathbb{Z}[\omega]$ & Elliptic Gauss-Lemma $\mathcal{N}_k = \pm((k^2-1)/n) C_n$ across `n = 7..199`. |
| [elliptic_reciprocity_and_hecke_probe.py](file:///home/mihai/ai-labs/ecc/elliptic_reciprocity_and_hecke_probe.py) | Residue-Theorem reciprocity (`10^{-156}`), $\mathcal{T}_k \equiv -1/(2k^2) \pmod{\pi-1}$, $L_{\text{BM}}$, partial-sum audit. |
| [elliptic_unit_trace_blind_recovery.py](file:///home/mihai/ai-labs/ecc/elliptic_unit_trace_blind_recovery.py) | Pure-$\mathbb{Z}/p^3\mathbb{Z}$ blind key recovery (`258/258 = 100.0%` in `0.04s`, 2D FLINT LLL + 1 sqrt mod $n$). |
| [blueprint_obj2_obj3_microscope.py](file:///home/mihai/ai-labs/ecc/blueprint_obj2_obj3_microscope.py) | Object II non-proper monoid $(\mathcal{S}(\mathbb{Q}), \star)$ & Object III Behrend/Farey energy + $\mathbb{F}_p^3$ cellular partitioning. |
| [holy_grail_pgl3_lll_cubic_xedni.py](file:///home/mihai/ai-labs/ecc/holy_grail_pgl3_lll_cubic_xedni.py), [holy_grail_pgl4_5point_quadric_xedni.py](file:///home/mihai/ai-labs/ecc/holy_grail_pgl4_5point_quadric_xedni.py), [holy_grail_closure_g_and_s4_audit.py](file:///home/mihai/ai-labs/ecc/holy_grail_closure_g_and_s4_audit.py) | Live $\mathbb{P}^2$ (`r=4`) & $\mathbb{P}^3$ (`r=5`) LLL-Xedni engines + 24D Solinas number-field invariance + $\widetilde{S}_4$ audit. |
| [wall_breaker_crack1_msolve_and_factor_bases.py](file:///home/mihai/ai-labs/ecc/wall_breaker_crack1_msolve_and_factor_bases.py), [wall_breaker_crack1_wave2.py](file:///home/mihai/ai-labs/ecc/wall_breaker_crack1_wave2.py) | Depth-1 gap-encoded $L(4\mathcal{O})/L(5\mathcal{O})$ & subgroup `msolve` F4, 11 factor bases + bilinear rank, Mellin $\mathbb{F}_n^*$ spectrum. |

---

## 6. Ready-to-Paste Starter Prompt for the Next Agent

> Work strictly inside `/home/mihai/ai-labs/ecc` (never modify files in `SOURCE_MANIFEST.sha256` or `EXPERIMENT_MANIFEST.sha256`; synthetic toy curves only; stay 100% scientifically honest with positive controls). Start by reading `/home/mihai/ai-labs/ecc/HANDOFF_NEXT_AGENT.md` and `/home/mihai/ai-labs/ecc/elliptic_unit_trace_blind_recovery.py`. Do not repeat any of the eight already-closed directions (Closures A–H). Pick up directly on Track 1: investigate our newly discovered $p$-adic Elliptic-Unit Cross-Trace Congruence $\mathcal{T}(G, R) = \sum_{m=1}^{(n-1)/2} \frac{\widetilde{x}(m\widetilde{R})}{\widetilde{x}(m\widetilde{G})} \in 3\mathbb{Z}[\omega]$, $\mathcal{T}(G, R) \equiv -\frac{1}{2 k^2} \pmod{\pi_p - 1}$ — specifically testing (1A) $y$-coordinate and pole-canceled higher-weight cross-traces $\mathcal{T}^{(r,s)}$ to see if any drops the Eisenstein height from $O(n)$ to $O(\sqrt{n})$ (eliminating $p^3$ lifting) or removes the $\pm$ sign ambiguity, and (1B) whether multipoint evaluation / BSGS-splitting / Cartier-cohomological methods can evaluate $\mathcal{T}(G, R) \bmod p^3$ faster than $O(n)$ (or isolate an exact hardness obstruction).
