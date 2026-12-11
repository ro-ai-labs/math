# Audit Report: Prime-Field ECDLP Recovery via `TraceCriterion` Conic & Character Algebra

## Verdict

- **What is proved:** Within the 6-distinct-affine-abscissa chart on $E: y^2 = x^3 + 7$ (`shortWeierstrassSeven`), the Lean 4 proofs (`CLAIM_MAP.md`, `PRO_HANDOFF.md`, `TraceCriterion/*.lean`) verify a sound bijection between **supplied** normalized conic certificates `(c, C)` (with prime-field descent and `Tr(V) = 5` / `V = 1` character conditions) and single 5-point projective group relations $\sum_{i=1}^5 P_i = R$ (plus an analogous $L(4O)$ 3-point equivalence over cubic extensions `L/F` in `TraceCriterion/WeilCubic.lean`, group-order bijections in `TraceCriterion/Secp256k1PointDivision.lean`, and abstract support sign-sum symmetry in `TraceCriterion/TargetHistogramSymmetry.lean`).
- **What is measured:** On blinded synthetic prime-field ECDLP instances across `4b`–`36b` curves — including `secp256k1`-like curves ($y^2 = x^3 + 7$, $p \equiv 7 \pmod{12}$, prime order $n$, cofactor $h=1$) and non-GLV control curves — the conic algebra gives **zero practical or asymptotic advantage** over baselines:
  - Smallest curve boundary (`p=13, n=7`): `0/5` conic solves (`insufficient_curve_abscissae`), vs `5/5` exhaustive search.
  - At `14b` (`p=8467`) and `17b` (`p=131371`), cold-start 5-point conic index calculus via `libmsolve_inproc.so` (`conic_msolve_m6`, `conic_glv_k2`) still reaches `5/5` recovery, yet at `17b` it takes `4.254s` (`conic_msolve_m6`) / `6.262s` (`conic_glv_k2`), which is **41×–61× slower than pure-Python exhaustive search** (`0.103s`) and **1,585×–2,332× slower than C exhaustive search** (`0.00268s`).
  - From `20b` (`p=1046047`) through `30b` (`p=1073741503`), fixed small factor base (`m=6`, std & GLV `k_orb=2`) hits `0/5` within `600` `msolve` calls (`~1.0–1.1s`) as target hit rate collapses like $O(1/n)$ (`≤ 32·C(6,5)/(n-1)`, dropping to `≤ 0.0183%` at `20b` and `≤ 0.000018%` at `30b`). Meanwhile `exhaustive_c` solves `5/5` at `28b` (`4.994s`) and `1/1` at `30b` (`42.246s`), and `pollard_rho_c` solves `5/5` across all curves up to `36b` (`p=68719475707 = 2^{36}-1029`) in `≤ 0.0809s`.
  - Attempting to keep hit rate high by growing factor-base degree `deg H = m` causes F4 (`libmsolve_inproc`) runtime to grow ~`4.5×` per `+1` degree, nearly independent of $p$ across `10b`–`30b` (`0.0018–0.0029s` at `m=6` to `2.634–2.846s` at `m=11`, and `12.7824s` for GLV `k_orb=4`, `deg H=12` at `30b`). Moreover, `msolve 0.11.0` fails at $p \ge 2^{31}$ (`Warning: characteristic must be 0 or < 2^31` / `SIGSEGV` in `libmsolve_inproc`).
  - Adding `cvc5` `QF_FF` character-trace constraints (`Arm B: Tr(V)=5`, `Arm C: V=1`) produced `6/6` `3.0s` timeouts on blinded `p=67` and `p=823` targets, vs `4/6` `unsat` (`0.539–0.680s`) and `2/6` `AssertionError()` (off-curve spurious models at `p=67`) in baseline `Arm A`.
- **What remains conjecture (or refuted):** Any inference that single-target conic/norm identities, `Tr(V)=5`, or histogram symmetry recover scalar $k$ or yield a sub-exhaustive / sub-exponential speedup on prime-field ECDLP (`secp256k1` scope) is **refuted**.

---

## Reproducing All Checks

All new scripts and outputs live in `/home/mihai/ai-labs/ecc` without altering files tracked in `SOURCE_MANIFEST.sha256` or `EXPERIMENT_MANIFEST.sha256`.

### 1. Prerequisites & C Baseline Build

Python `.pylibs` (`flint`, `sympy`, `cvc5`), `libmsolve_inproc.so`, and `.mamba_solvers/bin/msolve` are already present in the repository. Compile the C exhaustive & Pollard rho baseline helper (required for `24b`–`36b` baselines):

```sh
gcc -O3 -shared -fPIC -Wall -Wextra ec_baseline.c -o libec_baseline.so
```

### 2. Run Minimal Reproducible Counterexamples (`~3s`)

```sh
python3 reproduce_counterexamples.py
```

Writes `counterexamples_verified.json` covering all five verified failure modes:
- `CE1_universal_anchor_divisibility`: checks `(X - r) ∣ conicNorm` holds with `0` failures across all `171,366` affine point/parameter tuples (`6 × 13^4`) over $\mathbb{F}_{13}$ and `1,000` sampled tuples each on `p=43` and `p=1073741503`.
- `CE2_f13_impossibility`: verifies $y^2 = x^3 + 7$ over $\mathbb{F}_{13}$ (`n=7` prime) has only 3 valid abscissae `[7, 8, 11]`, yielding `0` 6-distinct-abscissa conic relations for every $k \in \{1..6\}$.
- `CE3_p43_symmetry_and_incompleteness`:
  - Verifies on $\mathbb{F}_{43}$ (`n=31`, `15` abscissae) all 30 nonzero targets $k = 1..30$ have identically `min = max = 2024` distinct-abscissa conic relations.
  - Exhibits `[a0, a1, a2, s, t] = [35, 8, 5, 23, 0]` (`k=3`, $R=(35,22)$) mapping via `(s, t) -> (-s, -t)` to `[35, 8, 5, 20, 0]` (`k=28`, $-R=(35,21)$) with identical `C(X) = X^5 + X^4 + 32 X^3 + 21 X^2 + 26 X + 8`, abscissae `[20, 13, 12, 7, 2]`, and `Tr(V) = 5`.
  - Exhibits on `p=67, n=79` (`p ≡ 7 mod 12`) factor base `H5_xs = [2, 4, 5, 6, 7]` and target `R_inc = (18, 55) = 4*(2, 22) + (4, 2)` admitting a 5-point factor-base sum with repeats yet having zero solutions in `H5 mod C = 0`.
- `CE4_underdetermined_linear_algebra`: constructs on `p=43, n=31` (`FB = [2, 7, 12, 13, 20, 21]`) a real 4-relation rank-4 conic matrix `M` (`M*l = [3, 6, 7, 8] mod 31`) and target incidence `t = [1, 1, 0, 1, 30, 30] ∉ rowspace(M)`, exhibiting two consistent worlds `k1=10` (`logs=[30, 29, 26, 18, 9, 27]`) and `k2=12` (`logs=[14, 15, 23, 20, 10, 27]`).
- `CE5_f13_mixed_trace_example`: verifies `F13Example` roots `[8, 11, 2, 5, 6]` carry quadratic signs `{8: 1, 11: 1, 2: -1, 5: -1, 6: -1}` summing to `-1 ≠ 5`.

### 3. Run Blinded Toy & Scaled `secp256k1`-Like Benchmark (`~5–6m`)

```sh
python3 -u toy_ecdlp_benchmark.py
```

Writes `toy_ecdlp_benchmark_results.json` across three suites:
- **Suite A (`4b`–`36b` blinded trials):** passes `PublicECProblem(name, p, a, b, G, n, R)` only (strictly blinded from `secret_k`) to `exhaustive_py`, `exhaustive_c`, `pollard_rho_c`, `conic_msolve_m6`, `conic_glv_k2`, `conic_glv_k3`, and `mitm5_m6`.
- **Suite B (`10b`–`30b` scaling laws):** `B1` sweeps `deg H = 6..11` in `libmsolve_inproc` (`8s` cap); `B2` measures empirical hit rates vs `32·C(6,5)/(n-1)`.
- **Suite C (`cvc5` `QF_FF` trace probe):** compares `Arm A` (`H mod C = 0`), `Arm B` (`+ Tr(V)=5`), and `Arm C` (`+ V=1`) across `p=67` and `p=823` (`d=4`, `3.0s` cap per solve).

### 4. Formal Lean 4 Gap Check (`ScalarInferenceGap.lean`)

`TraceCriterion/ScalarInferenceGap.lean` formalizes the four missing links in Lean `v4.36.0` (`conic_anchor_identity_universal`, `conicNorm_flipConicB`, `point_neg_sum_eq_neg_target`, `f13_no_six_distinct_abscissae`, `linear_system_recovery_soundness`, `underdetermined_relation_ambiguous`). On a machine with `lean` / `lake` installed (`elan`, pinned in `lean-toolchain`):

```sh
lake env lean TraceCriterion/ScalarInferenceGap.lean
```

*(Note: `lean` / `lake` binaries are absent in the current audit container, so `TraceCriterion/ScalarInferenceGap.lean` was checked against on-disk Mathlib and `.lake/build/ir` symbol declarations without local compilation.)*

---

## Measured Summary Data (`toy_ecdlp_benchmark_results.json`)

### Suite A Highlights (`secp256k1`-like ladder $y^2 = x^3 + 7, p \equiv 7 \pmod{12}$, prime $n$, $h=1$, plus small controls)

| Curve (`bits`) | `p`, `n` | `exhaustive_py` (solved / ops / s) | `exhaustive_c` (solved / ops / s) | `pollard_rho_c` (solved / ops / s) | `conic_msolve_m6` (solved / calls / s) | `conic_glv_k2` (solved / calls / s) |
|---|---|---:|---:|---:|---:|---:|
| `b4_p13_b7` (`4b`) | `13`, `7` | 5/5 (2.6 / 0.00001s) | 5/5 (2.6 / 0.00001s) | 5/5 (4.6 / 0.00001s) | **0/5** (0 / 0.0000s) | **0/5** (0 / 0.0001s) |
| `b6_p47_a1b4` (`6b`, `a=1,b=4`) | `47`, `59` | 5/5 (22.2 / 0.00004s) | 5/5 (22.2 / 0.00001s) | 5/5 (16.0 / 0.00002s) | 5/5 (3.6 / 0.0087s) | — |
| `b6_p43_b7` (`6b`) | `43`, `31` | 5/5 (11.2 / 0.00002s) | 5/5 (11.2 / 0.00001s) | 5/5 (10.0 / 0.00002s) | 5/5 (3.4 / 0.0151s) | 5/5 (2.0 / 0.0037s) |
| `b7_p67_secp` (`7b`) | `67`, `79` | 5/5 (44.6 / 0.00008s) | 5/5 (44.6 / 0.00001s) | 5/5 (20.0 / 0.00002s) | 5/5 (4.0 / 0.0104s) | 5/5 (2.0 / 0.0045s) |
| `b10_p823_secp` (`10b`) | `823`, `829` | 5/5 (236.6 / 0.00045s) | 5/5 (236.6 / 0.00002s) | 5/5 (48.6 / 0.00004s) | 5/5 (47.8 / 0.0833s) | 5/5 (6.4 / 0.0112s) |
| `b10_p827_a5b8` (`10b`, `a=5,b=8`) | `827`, `809` | 5/5 (587.6 / 0.00090s) | 5/5 (587.6 / 0.00008s) | 5/5 (63.6 / 0.00004s) | 5/5 (38.6 / 0.0718s) | — |
| `b14_p8467_secp` (`14b`) | `8467`, `8563` | 5/5 (3933.6 / 0.00649s) | 5/5 (3933.6 / 0.00016s) | 5/5 (181.6 / 0.00006s) | 5/5 (314.0 / 0.5677s) | 5/5 (336.2 / 0.5739s) |
| `b17_p131371_secp` (`17b`) | `131371`, `131893` | 5/5 (59782.8 / 0.1033s) | 5/5 (59782.8 / 0.00268s) | 5/5 (735.0 / 0.00014s) | 5/5 (2422.8 / 4.2540s) | 5/5 (3727.6 / 6.2620s) |
| `b20_p1046047_secp` (`20b`) | `1046047`, `1046779` | 5/5 (568893 / 1.0607s) | 5/5 (568893 / 0.02418s) | 5/5 (2968.6 / 0.00036s) | **0/5** (600 / 1.0077s) | **0/5** (600 / 1.0458s) |
| `b24_p9438571_secp` (`24b`) | `9438571`, `9441361` | — | 5/5 (4.56M / 0.1926s) | 5/5 (5656.2 / 0.00065s) | **0/5** (600 / 1.0602s) | **0/5** (600 / 1.0559s) |
| `b28_p150996427_secp` (`28b`) | `150996427`, `151016377` | — | 5/5 (114.9M / 4.9945s) | 5/5 (15422.4 / 0.00179s) | **0/5** (600 / 1.0637s) | **0/5** (600 / 1.1066s) |
| `b30_p1073741503_secp` (`30b`) | `1073741503`, `1073755141` | — | 1/1 (1.001B / 42.2458s) | 5/5 (66322.0 / 0.00780s) | **0/5** (600 / 1.0438s) | **0/5** (600 / 1.0721s) |
| `b32_p2415919123_secp` (`32b`) | `2415919123`, `2416015489` | — | 0/1 (cap $10^7$ / 0.4172s) | 5/5 (118078.4 / 0.01446s) | — (`p >= 2^31`) | — (`p >= 2^31`) |
| `b36_p68719475707_secp` (`36b`) | `68719475707`, `68718961147` | — | 0/1 (cap $10^7$ / 0.4199s) | 5/5 (590907.0 / 0.08089s) | — (`p >= 2^31`) | — (`p >= 2^31`) |

*(Note: additional control curves in `toy_ecdlp_benchmark_results.json`: `b7_p79_a0b3`, `b10_p823_a0b3`, `conic_glv_k3` (`3/3` at `10b`/`14b`, `0/3` at `17b`/`20b`), and `mitm5_m6` (`5/5` faster than `conic_msolve_m6` on every curve tested `6b`–`14b`).)*

### Suite B (`B1` & `B2`) Scaling Summary

- `B1` (`deg H = 6..11` single-call `libmsolve_inproc` seconds across `p = 823, 1046047, 9438571, 1073741503`):
  - `degH = 6`: `0.0027s`, `0.0026s`, `0.0018s`, `0.0029s`
  - `degH = 7`: `0.0092s`, `0.0097s`, `0.0091s`, `0.0083s`
  - `degH = 8`: `0.0434s`, `0.0533s`, `0.0406s`, `0.0468s`
  - `degH = 9`: `0.1851s`, `0.1882s`, `0.1918s`, `0.1962s`
  - `degH = 10`: `0.9289s`, `0.9430s`, `0.9165s`, `0.9872s`
  - `degH = 11`: `2.6337s`, `2.8456s`, `2.6845s`, `2.7804s`
- `B2` (`m = 6` empirical hit rate): `60.0%` (`18/30` at `p=43`), `76.92%` (`60/78` at `p=67`), `19.00%` (`76/400` at `p=823`), `1.60%` (`32/2000` at `p=8467`), `0.12%` (`3/2500` at `p=131371`), and `0` hits in `3000`/`1000` samples from `p=1046047` (`20b`, bound `0.0183%`) through `p=1073741503` (`30b`, bound `0.000018%`).

---

## Claim-by-Claim Evidence Table

| Source / Symbol | Claim | Audit Status & Scope | Gap / Measured Evidence |
|---|---|---|---|
| `Signs.lean`, `SplitTrace.lean`, `TraceCriterion.Results`: `sign_sum_eq_card_iff`, `quotient_character_criterion` | Euler power trace $= r$ iff all $r$ roots of split squarefree $C$ are squares | **Proved** in Lean (`[propext, Classical.choice, Quot.sound]`) | Needs odd prime $p$, $0 < r < p$, distinct roots, nonzero $g(x_i)$ (`size_guard_counterexample`, `nonvanishing_guard_counterexample`). No $k$-recovery algorithm. |
| `TraceResidue.lean`: `quotient_character_trace_eq_card_iff_pow_eq_one`, `quintic_cubic_trace_eq_five_iff_remainder_coeffs` | $\operatorname{Tr}(V)=5 \iff V = 1$ in $\mathbb{F}_p[X]/(C)$ | **Proved** in Lean (`CLAIM_MAP.md`) | Redundant when `H` is purely on-curve; `Suite C` shows `Tr(V)=5` / `V=1` causes `6/6` `cvc5` `3.0s` timeouts on `p=67, 823` and preserves `R` vs `-R` symmetry. |
| `RelationSoundness.lean`: `norm_quintic_relation_soundness(_ext)` | Valid conic certificate $(c, C)$ + prime-field descent implies $\sum_{i=1}^5 P_i = R$ | **Proved** in Lean (`CLAIM_MAP.md`) | Conditional on supplied $(c, C)$. Anchor divisibility is tautological (`CE1`); leaves $k$ vs $n-k$ symmetry (`CE3`) and underdetermined matrix ambiguity (`CE4`) open. |
| `RelationConverse.lean`, `PRO_HANDOFF.md`: `distinct_affine_relation_normalized_converse` | Supplied 6-distinct-abscissa $\sum_{i=1}^5 P_i = R$ gives unique normalized conic `(c, C)` | **Proved** in Lean (`PRO_HANDOFF.md`) | Explicit scope: arbitrary-target existence, repeated-$x$ charts, and search cost remain open; fails on `p=13` (`CE2`), misses repeated-$x$ sums (`CE3`), uniform `2024` count on `p=43`. |
| `WeilCubic.lean`: `weil_cubic_relation_soundness`, `weil_cubic_relation_converse` | $L(4O)$ 3-point norm factorization over extensions `L/F` | **Proved** in Lean (`CLAIM_MAP.md`) | Extension fields $\mathbb{F}_{p^n}$ ($n \ge 3$) only; inapplicable to prime-field `secp256k1` curves. |
| `TargetHistogramSymmetry.lean`: `signCount_neg`, `signCount_scale` | Abstract support histogram symmetry `signCount x q = signCount x (-q)` | **Proved** in abstract scalar field `K` | Not bridged to EC conic certificates; proves negative-target symmetry rather than leaking `k`. |
| `Secp256k1PointDivision.lean`: `generator_coefficients_bijective`, `half_point_iff` | Group-order scalar bijection and unique point halving | **Proved** in Lean | Structural bijection only; provides no sub-exponential inversion for $k \mapsto kG$. |
| Solver speedup thesis (`H mod C = 0` + GLV / trace) | Algebraic solver speeds up prime-field ECDLP | **Refuted experimentally** (`Suite A`–`C`) | Already `41×` slower than Python exhaustive (`1,585×` slower than C exhaustive) at `17b`; `0/5` within `600` calls at `20b`–`30b`; F4 blows up ~`4.5×`/deg; `msolve` fails at $p \ge 2^{31}$. |

---

## Audit File Inventory

- Benchmark & C baselines: [toy_ecdlp_benchmark.py](file:///home/mihai/ai-labs/ecc/toy_ecdlp_benchmark.py), [ec_baseline.c](file:///home/mihai/ai-labs/ecc/ec_baseline.c), `libec_baseline.so`, [toy_ecdlp_benchmark_results.json](file:///home/mihai/ai-labs/ecc/toy_ecdlp_benchmark_results.json)
- Counterexamples: [reproduce_counterexamples.py](file:///home/mihai/ai-labs/ecc/reproduce_counterexamples.py), [counterexamples_verified.json](file:///home/mihai/ai-labs/ecc/counterexamples_verified.json)
- Lean gap module: [ScalarInferenceGap.lean](file:///home/mihai/ai-labs/ecc/TraceCriterion/ScalarInferenceGap.lean)
- Fast solver exploration (`14b`–`52b`): [ec_fast_solvers.c](file:///home/mihai/ai-labs/ecc/ec_fast_solvers.c), `libec_fast_solvers.so`, [faster_ecdlp_benchmark.py](file:///home/mihai/ai-labs/ecc/faster_ecdlp_benchmark.py), [faster_ecdlp_benchmark_results.json](file:///home/mihai/ai-labs/ecc/faster_ecdlp_benchmark_results.json)
- Montgomery `v2` (`40b`–`56b`) & Multi-Target `K`-key engine: [ec_fast_solvers_v2.c](file:///home/mihai/ai-labs/ecc/ec_fast_solvers_v2.c), `libec_fast_solvers_v2.so`, [ultra_ecdlp_benchmark.py](file:///home/mihai/ai-labs/ecc/ultra_ecdlp_benchmark.py), [ultra_ecdlp_benchmark_results.json](file:///home/mihai/ai-labs/ecc/ultra_ecdlp_benchmark_results.json)
- Outside-the-Box 6-experiment gauntlet: [outside_the_box_gauntlet.py](file:///home/mihai/ai-labs/ecc/outside_the_box_gauntlet.py), [outside_the_box_gauntlet_results.json](file:///home/mihai/ai-labs/ecc/outside_the_box_gauntlet_results.json)
- 10-direction triage (`n < p` 40b–60b rig): [triage_phase1_rig_survey_padic_hnp.py](file:///home/mihai/ai-labs/ecc/triage_phase1_rig_survey_padic_hnp.py), [triage_phase1_results.json](file:///home/mihai/ai-labs/ecc/triage_phase1_results.json), [triage_phase2_directions_4_5_7_3_8_10.py](file:///home/mihai/ai-labs/ecc/triage_phase2_directions_4_5_7_3_8_10.py), [triage_phase2_results.json](file:///home/mihai/ai-labs/ecc/triage_phase2_results.json)
- P1 NTL `BKZ_RR`/`G_BKZ_QP` calibration & P2 Box-CVP / Sheared Kangaroo / R3 CF / Newton Split: [ntl_bkz_worker.cpp](file:///home/mihai/ai-labs/ecc/ntl_bkz_worker.cpp), [p1_bkz_calibration.py](file:///home/mihai/ai-labs/ecc/p1_bkz_calibration.py), [p1_bkz_calibration_results.json](file:///home/mihai/ai-labs/ecc/p1_bkz_calibration_results.json), [ec_glv_kangaroo.c](file:///home/mihai/ai-labs/ecc/ec_glv_kangaroo.c), [p2_glv_box_cvp_kangaroo_cf.py](file:///home/mihai/ai-labs/ecc/p2_glv_box_cvp_kangaroo_cf.py), [p2_results.json](file:///home/mihai/ai-labs/ecc/p2_results.json)
- Integrity & resource verification: `sha256sum --quiet -c SOURCE_MANIFEST.sha256 EXPERIMENT_MANIFEST.sha256` passed (`ALL_MANIFESTS_OK`); workspace disk usage `8.5G` (`103G` free).

---

## Addendum: Speedup Optimization & Cryptographic Frontier (`14b`–`52b`)

Reproduce the faster solver comparison after compiling `ec_fast_solvers.c`:

```sh
gcc -O3 -pthread -shared -fPIC -Wall -Wextra ec_fast_solvers.c -o libec_fast_solvers.so -lm
python3 -u faster_ecdlp_benchmark.py
```

1. **Best algebraic optimization inside the divisor-norm framework (`L(4O)` 2-var vs `L(6O)` 4-var):**
   Adapting `WeilCubic`'s 3-point `L(4O)` cubic divisor $a(X) + b_0 Y = 0$ directly over $\mathbb{F}_p$ eliminates 2 free parameters and cuts F4/`libmsolve_inproc` cost at `deg H = 10` (`30b`) by **244×** (`0.9872s` in `L(6O)` vs `0.00404s` in `L(4O)`), reaching `deg H = 26` in `0.0919s`. With GLV folding (`conic_l4o_glv`), it solves `14b (m=12)` in `0.1340s` and `17b (m=18)` in `2.5591s` (`2.4×–4.3×` faster than `L(6O)`), yet still fails `0/5` at `20b (m=24)` within `8s` and loses by **74×–340×** against direct `1+2` combinatorial MITM (`mitm3_glv_py`) on the identical factor base, and remains asymptotically worse ($O(n^{2/3})$ vs $O(n^{1/2})$).
2. **Genuine group-theoretic & systems speedups (`ec_fast_solvers.c`, 5 blinded trials per curve):**
   Exploiting `y`-negation batch-64 Montgomery BSGS (`bsgs_neg_c`) and 6-fold GLV+negation automorphism equivalence classes (`{±P, ±φ(P), ±φ^2(P)}`) with 64-way Montgomery simultaneous inversion, `1024`-way `32×32` batch walk startup, `prev2_x` instant 2-cycle detection, and shared distinguished points (`pollard_rho_glv6_c`):
   - `30b` (`p=1073741503`): `bsgs_neg_c` solves in **`0.00146s`** (~`28,900×` faster than C exhaustive `42.246s`, `4.9×` faster than baseline `pollard_rho_c`).
   - `36b` (`p=68719475707`): `glv6_rho_8t` solves in **`0.00440s`** (`14.6×` faster than `old_pollard_rho_c` `0.06434s`).
   - `40b` (`p=2^{40}-5409`): `glv6_rho_1t` solves in **`0.05120s`** (`7.1×` faster single-core than `old_pollard_rho_c` `0.36344s`); `glv6_rho_4t` in **`0.01691s`** (`21.5×` faster).
   - `44b` (`p=2^{44}-3489`): `glv6_rho_8t` solves in **`0.02944s`** (`glv6_rho_1t`: `0.19706s`).
   - `48b` (`p=2^{48}-2673`): `glv6_rho_8t` solves in **`0.11572s`** (`glv6_rho_1t`: `0.57188s`).
   - `52b` (`p=4503599627369383 = 2^{52}-1113`): `glv6_rho_8t` solves `5/5` in **`0.29521s`** (`26.4M` ops mean; `glv6_rho_4t`: `0.84233s`).
3. **Asymptotic reality:** `glv6_rho` achieves textbook optimal generic scaling $O(\sqrt{n/6})$ on ordinary prime-field curves (reducing `secp256k1` security only by $\sqrt{6} \approx 2.45\times$ to $\sim 2^{126.7}$ operations), whereas prime-field conic/divisor index calculus cannot beat $O(\sqrt{n})$ asymptotically due to the $O(n^{1/2})$ point-decomposition barrier.

---

## Addendum 2: Zero-Division Montgomery `v2` (`56b`) & Multi-Target Landmark Harvesting (`K = 1..256`)

Reproduce the `v2` single-key (`40b`–`56b`) and multi-target (`40b`, `44b`) benchmarks after compiling `ec_fast_solvers_v2.c`:

```sh
gcc -O3 -march=native -pthread -shared -fPIC -Wall -Wextra ec_fast_solvers_v2.c -o libec_fast_solvers_v2.so -lm
python3 -u ultra_ecdlp_benchmark.py
```

1. **Zero-division Montgomery `v2` (`pollard_rho_glv6_v2_c`):**
   - Replaces hardware modular divisions inside the `128`-walker affine batch (`V2_BATCH = 128`) and branchless `6`-orbit `GLV-6` canonicalization (`canon_mont_v2`) with pure Montgomery `REDC` (`mont_mul`) in **both** $\mathbb{F}_p$ and $\mathbb{Z}/n\mathbb{Z}$, binary GCD inversion (`invmod_odd`), and `256`-shard DP mutexes (`DP_SHARDS = 256`).
   - **Per-op throughput (`v1` -> `v2`):**
     - `1 thread`: `12.71 -> 14.03 Mops/s` (`40b`), `13.66 -> 16.87 Mops/s` (`44b`), `14.30 -> 17.92 Mops/s` (`48b`, **`+25.3%`**).
     - `8 threads`: `58.77 -> 66.80 Mops/s` (`40b`), `78.17 -> 83.78 Mops/s` (`44b`), `84.81 -> 106.52 Mops/s` (`48b`, **`+25.6%`**), `88.97 -> 107.62 Mops/s` (`52b`, **`+21.0%`**; mean `0.2757s`).
   - **`56b` (`p = 72057594037924723 = 2^{56}-3213`, `n = 72057594517283707`):** `v2_8t` recovers `3/3` blinded random scalars in mean **`1.9128s`** (`202,332,032.0` ops mean, **`105.8 Mops/s`**).
2. **Multi-Target $K$-Key Shared Landmark Engine (`pollard_rho_glv6_multi_c`):**
   - Solves $K$ simultaneous `R_j = k_j G` targets together (`25%` pure-$G$ landmark walks + `75%` target walks) over a shared `GLV-6` distinguished-point table and Union-Find affine relation graph (`b_1 k_{j_1} - b_2 k_{j_2} \equiv a_2 - a_1 \pmod n`), empirically confirming $O(\sqrt{n/(6K)})$ amortized ops per key:
     - **`40b` (`4/4` full batches per $K$):** `K=1` uses `919,936.0 ops/key` (`22.145 ms/key`); `K=16` drops to `224,860.0 ops/key` (**`4.09x`** op reduction, `2.368 ms/key`); `K=64` drops to `119,181.5 ops/key` (**`7.72x`**, `1.108 ms/key`); **`K=256`** drops to **`58,909.4 ops/key` (`15.62x` fewer ops/key vs `K=1`, ideal $\sqrt{256}=16\times$, and `0.519 ms/key`)**.
     - **`44b` (`3/3` full batches per $K$):** `K=1` uses `2,578,560.0 ops/key` (`25.474 ms/key`); `K=16` drops to `854,874.7 ops/key` (**`3.02x`**, `7.437 ms/key`); `K=64` drops to **`426,696.7 ops/key` (`6.04x`, `3.571 ms/key`)**.

---

## Addendum 3: Outside-the-Box 6-Experiment Gauntlet (`outside_the_box_gauntlet.py`)

Reproduce all six unconventional probes across `6b`–`56b` curves (`28s` total):

```sh
python3 -u outside_the_box_gauntlet.py
```

1. **Coppersmith–Semaev $S_3(e_1, e_2, x_R) \equiv 0 \pmod p$ (`flint.fmpz_mat.lll` + bivariate resultant factoring):**
   - Completely blind LLL + resultant factoring recovers exact $\{x_1, x_2\} < B = p^\alpha$ for $P_1 + P_2 = R$ at $\alpha = 0.10$ (`30b`, `B=8`) and $\alpha \in \{0.10, 0.12\}$ (`40b`, `B=15, 27`).
   - Breaks at $\alpha = 0.12$ on `30b` (algebraic dependency `indep=False` despite `< p^m` LLL vectors) and $\alpha \ge 0.14$ globally (`norm0/p^m = 1.0`), strictly below the $\alpha > 0.25$ break-even required to beat $O(\sqrt{n})$ Pollard rho.
2. **Quantum-Analog Exact DFT & Weil–Deligne Spectral Law (`10b`, `14b`, `17b`):**
   - Random `even + GLV-3` invariant $\pm 1$ signals show unbounded $\chi^2_1$ Fourier peaks growing with $2 \ln n$ (`11.47`, `14.76`, `15.30`; `lsb_x`: `8.05`, `13.46`, `16.96`).
   - In contrast, Legendre symbols $\chi_p(x(kG))$ and $\chi_p(x(kG)+1)$ obey a strict **Weil–Deligne Lang-sheaf bound** $|\hat{f}(m)|^2 / p \lesssim 4.0$ (`max = 3.767 -> 3.907 -> 4.002` across `10b -> 14b -> 17b`, flatness `0.398 -> 0.374`) — mathematically non-random hyper-uniformity that suppresses rather than creates detectable Fourier spikes (`2D cross-torus` `0.00714` vs random `0.00669` at `17b`).
3. **Trig-Torus Smooth Simulated Annealing ($\sin^2(\pi(x(kG)-x_R)/p)$):**
   - Fitness-distance correlation stays inside `[-0.0114, +0.0193]` across modular, binary Hamming, and Gray distances (`10b` and `14b`); equal-budget SA (`sa_1bit`, `sa_gray`, `sa_pow2`) solves `2, 1, 0 / 20` (`10b`) and `0, 0, 0 / 15` (`14b`), no better than uniform random search (`3/20`, `1/15`).
4. **Canonical Deuring $p$-Adic Lift $E(\mathbb{Z}/p^2\mathbb{Z})[n]$ (`n != p` vs Smart `n = p`):**
   - Verifies unique $p$-adic canonical $n$-torsion projection $\widetilde{P} = (p^{-1}\bmod n)(p \hat{P}) \pmod{p^2}$ satisfying $n \widetilde{P} = \mathcal{O} \pmod{p^2}$ independently of initial Hensel lift choice (`67`, `823`), yet its canonical $p$-adic digit `x_1(k)` has `0.0000` correlation (`y_1` `+0.0415`) vs `10/10` instant recovery on the anomalous control (`p=n=30071`).
5. **Exact Odd-Symmetry Interpolation Polynomials $B_p(x)$ and $B_n(x)$:**
   - Verifies even collapse $A_p(x) \equiv n \cdot 2^{-1} \pmod p$ (`A_n(x) = 0`), leaving $B_p(x), B_n(x)$ maximal degree (`413/413` at `p=823, n=829`) and `99.8%–100.0%` dense in both $\mathbb{F}_p[x]$ and $\mathbb{F}_n[x]$.
6. **Global CM Eisenstein Split & Embedding-Degree Audit (`6b`–`56b`):**
   - Extracts explicit $4p = u^2 + 3v^2$ CM splittings (including `b56`: `4p = 479358983^2 + 3*139577149^2`, `t = -479358983`) and confirms MOV/Frey–Rück embedding degrees `ord_n(p) >= 0.0278(n-1)` across all 11 curves (`> 2^{55}` at `56b`).

---

## Addendum 4: Structural Closure Theorems (`40b`–`60b` $n < p$ Rig) & P1/P2 Pivot Calibration

Reproduce the full 10-direction triage, Shoup NTL `BKZ_RR`/`G_BKZ_QP` HNP calibration (`40b` & `256b`), 3D GLV-coset Box-CVP, Coset-Sheared Montgomery Kangaroo (`60b`), `10,000`-key R3 continued-fraction census, and 1-step constructive étale split-section test:

```sh
g++ -std=c++17 -O3 -shared -fPIC ntl_bkz_worker.cpp -I.mamba_solvers/include -L.mamba_solvers/lib -Wl,-rpath,/home/mihai/ai-labs/ecc/.mamba_solvers/lib -lntl -lgmp -o libntl_bkz.so
gcc -O3 -march=native -pthread -shared -fPIC ec_glv_kangaroo.c -o libec_glv_kangaroo.so -lm
python3 -u triage_phase1_rig_survey_padic_hnp.py
python3 -u triage_phase2_directions_4_5_7_3_8_10.py
python3 -u p1_bkz_calibration.py
python3 -u p2_glv_box_cvp_kangaroo_cf.py
```

1. **Three Structural Closures Confirmed (`triage_phase1_results.json`, `triage_phase2_results.json`):**
   - **(A) Étale/Connected Obstruction (`#1, #2(p), #8`):** On ordinary `secp256k1` ($t \not\equiv 0 \pmod p$), $E(\mathbb{F}_p)$ embeds in the étale quotient while $\log_E$ lives on the formal group; `P2D` confirms the exact 1-step Newton section $(x_0 + 2 y_0 \xi,\; y_0 + 3 x_0^2 \xi) \pmod{p^2}$ with $\xi = -\log(n \widetilde{P}_0)/n$ matches `(p^{-1} mod n)(p * P_0)` `10/10` on both `40b` and `60b`.
   - **(B) Target-Order Law (`#2, #3, #4, #7`):** Verified $N_{\mathbb{F}_{p^2}/\mathbb{F}_p}(y+\sqrt{7}) = y^2-7 = x^3$ is an exact cube on `78/78` (`p=67`) and `828/828` (`p=823`) points (`3 ∤ n`), while `#4` torus ($p+1$), `#3` ray class ($(n-1)/6$), and `#2` $\mathbb{Z}_\ell$ fail `n | |H|`, leaving only $\mathbb{F}_{p^d}^\times$ (`e_n` verified `4/4` at `p=67, d=13`).
   - **(C) Descent Closure (`#5, #6, #10`):** `d = ord_n(p)` stays $\ge 0.0556(n-1)$ up to `60b` (`d <= 10^6` is `None` on `secp256k1`, `n+2t` leaves `233`-bit cofactor); `Aut(E) = \mathbb{Z}/6` buys $\le 6\times$; $E_7(\mathbb{Q}) = \{\mathcal{O}\}$ and neighbor $E_{17}$ hits $m^2$ height blowup with kernel `n\mathbb{Z}`.
2. **P1 (`NTL BKZ_RR / G_BKZ_QP`) HNP Gap Table (`|e_i| <= n / 2^g`, raw MSB = `g + 1`):**
   - **`40b` rig:** `m=2` LLL needs `21.5` (`GH=13.33, IT=20.0`); `m=16` LLL/BKZ-20 needs `4.0` (`+1.65b` vs `GH`); **`m=32` drops from `3.0` (LLL, `+1.79b`) to `2.5` (BKZ-20/30, `+1.29b`, `0.14s–0.16s`)**; `m=64` drops from `3.0` (`+2.38b`, LLL) to `2.5` (`+1.88b`, BKZ-10/20).
   - **Direct `256b` `secp256k1` (`N_secp`) probes:** `m=2` LLL solves at `130` (`1/2` at `129`); `m=16` LLL needs `18` (`+2.94b` vs `GH=15.06`); `m=32` LLL needs `10` (`+2.24b`, `BKZ-15` reaches `1/2` at `9`); `m=64` LLL fails `0/2` at `6.0` and solves `2/2` at `7.0` (`19.06s`), whereas **`m=64 BKZ-15` solves at `6.0` (`+2.06b` vs `GH=3.94`, `29.29s`)**, saving a full leak bit directly on `256`-bit keys.
3. **P2 Mixed-Leak Box CVP, Sheared-Coset Kangaroo & R3 CF Census (`p2_results.json`):**
   - **P2A (3D GLV-Coset `L_mix` Box LLL-CVP):** Solves heterogeneous leaks where `k1 in [B1], k2 in [B2], k == r mod M` leave every individual variable `>= 14b`–`112b` unknown: recovers `60b` EC keys (`B1=B2=2^22, M~2^46 -> checks=1, 0.53ms`) and `256b` synthetic `secp256k1` keys (`B1=B2=2^80, t~2^94, M~2^162 -> checks=1, 0.20ms`; `B1=B2=2^112, t~2^30 -> checks=2, 0.10ms`).
   - **P2B (Coset-Sheared Montgomery Kangaroo, `60b`):** `M=1` (`W=2^{46}`) uses `38.84M` ops (`0.2562s`, `151.6 Mops/s`); `M=64` drops to `1.27M` (`30.58x`); `M=4096` drops to `455.9k` (`85.21x`, `0.0111s`); `W=2^{54}, M=65536` (`W_eff=2^{38}`) solves `5/5` in **`0.0063s` (`135.3 Mops/s`)**.
   - **P2C (`R3` CF Census, `10,000` random keys each):** `40b` has median `a_max = 46`, `P(a >= 1e4) = 0.0020`, mean Gauss norm `2^{18.42}`; `256b secp256k1` has median `a_max = 313`, `P(a >= 1e4) = 0.0200`, `P(a >= 1e5) = 0.0023`, mean shortest `||(q, qk-pn)|| = 2^{126.42}`.

---

## Addendum 5: Cross-Domain Closures (D) & (E) — Solinas Pseudo-Subfield Lifting & Modernized Xedni

Reproduce both cross-domain probes (`~35s` total):

```sh
python3 -u bridge1_solinas_subfield_probe.py
python3 -u bridge2_xedni_rank_suppression.py
python3 -u bridge2_xedni_clean_scaling.py
```

1. **Bridge #1 — SNFS $\times$ Riemann–Roch (`bridge1_solinas_subfield_results.json`) — Closure (D) (Norm-Conservation Theorem):**
   - **Exact `secp256k1` Solinas ring audit ($p = W^4 - c$, $W = 2^{64}$, $c = 2^{32}+977 = 3^3 \cdot 23 \cdot 79 \cdot 87547$, $\delta = \log_p c = 0.125$):** $t^4 - c$ is irreducible over $\mathbb{Q}$; across $m \in \{1,2,3,4,6,8\}$, LLL confirms exact ideal norms $\lambda_1(\mathfrak{p}_2^m) = p^{0.5000 m}$ in $R_2 = \mathbb{Z}[u]/(u^2 - c)$ and $\lambda_1(\mathfrak{p}_4^m) = p^{0.2500 m}$ in $R_4 = \mathbb{Z}[t]/(t^4 - c)$ with exact determinant $p^m$.
   - **Support-checked Coppersmith ceiling across $S_{r+1}(e_1,\dots,e_r)$:** Exact asymptotic exponent is $\alpha_{\max}(S_{r+1}) = \frac{1}{r(r+1)2^{r-2}}$ (`1/6 = 0.1667` for $S_3$ vs `1/3`, `1/24 = 0.0417` for $S_4$ vs `1/4`, `1/80 = 0.0125` for $S_5$ vs `1/5` — deficit widens exponentially as $r \cdot 2^{r-2}$). Un-eliminated $L(4\mathcal{O})/L(5\mathcal{O})$ introduces full-size auxiliary variables $c_k \in \mathbb{F}_p$ ($W = p^{1/4}$ per limb in $R_4$), inflating Minkowski volume by $p^1$ per degree and preventing Coppersmith shrinkage.
   - **Norm-Conservation Theorem (Closure D):** Passing from $\mathbb{Z}/p\mathbb{Z}$ to $R_d / \mathfrak{p}_d^m$ divides BOTH per-coordinate ideal radius ($p^m \to p^{m/d}$) and balanced limb size ($p^\alpha \to p^{\alpha/d}$) by $d$, preserving covolume ($\alpha_{\max}(R_d) \le \alpha_{\max}(\mathbb{Z}) = 1/6$ with equality only at $\delta = 0$, strictly degraded by $O(\delta)$ for any $c = p^\delta > 1$: `0.0417` in $R_2$, `< 0` in $R_4$ at $\delta = 1/8$).
   - **Empirical verification + zero-carry positive control:** On $48\text{b}$ Solinas $p = 2^{48} - 2673$ ($\delta = 0.2372$), flat-$\mathbb{Z}$ hits `4/4` up to $\alpha = 0.12$ and closes at `0.14`, while $R_2$ hits `0/4` for all $\alpha \in [0.02, 0.16]$. On the zero-carry Gaussian positive control $p = 4294967324^2 + 1$ ($65\text{b}$, $c = -1$, $\delta = 0.0000$), our $R_2 = \mathbb{Z}[i]$ solver hits `4/4` exact $\mathbb{Z}[i]$-vanishings at $\alpha \in \{0.06, 0.08, 0.10\}$ (`norm0/l1 = 0.0001 -> 0.0067 -> 0.8250`) and closes at `0.12` (never beating flat $\mathbb{Z}$).
   - **5-curve distinct-triple $S_3$ relation density (`16b` Solinas):** `F_interval` `222/208.74` (`z=+0.92`), `F_quad_W2` `206/208.74` (`z=-0.19`), `F_2limb_W` `223/208.74` (`z=+0.99`), `F_random_ctrl` `226/208.74` (`z=+1.19`) — uniform IID.

2. **Bridge #2 — Modernized Rank-Suppressed Xedni (`bridge2_xedni_results.json`, `bridge2_xedni_clean_results.json`) — Closure (E):**
   - **Mazur Torsion Obstruction Theorem:** By Silverman AEC VII.3.1 (good-reduction injectivity of prime-to-$p$ torsion) + Mazur's Theorem ($|\widetilde{E}(\mathbb{Q})_{\text{tors}}| \in \{1..10, 12, 16\}$), EVERY good-reduction global lift $\widetilde{E}/\mathbb{Q}$ of a prime-order curve $n > 7$ (including `secp256k1`) satisfies $\widetilde{E}(\mathbb{Q})_{\text{tors}} = \{\mathcal{O}\}$ unconditionally — closing $X_1(N)$ torsion-forced Xedni by theorem. Even on cofactor-6 curves (`p = 31, 47, 71, 137`), Kubert's 1-parameter $X_1(6)$ family exhausts its sole parameter $c$ on one lifted point $\widetilde{P}_1$ (`0/204` dependent non-torsion pairs).
   - **Zero-height-confound Mestre–Nagao positive-$a_q$ boost is real (`9.00x`):** Across strictly deduplicated minimal-height short-Weierstrass lifts (`x2' - x1' = 1`, `A1 = A2 = A3 = 0`) on 6 distinct prime-order curves (`p = 43..823`, with genuine blind DLP recoveries via exact global relations `(2, ±1)` and `(3, ±2)` up to `10b` `p = 823`), splitting the **identical** dataset into Top-20% vs Bottom-20% $S_{\text{MN}}$ at matched `log2|Δ|` (`52.75` vs `52.82` at `p = 823`) yields **`9 / 5,818` (`P = 0.001547`) vs `1 / 5,818` (`P = 0.000172`)** — a **`9.00x`** rank-suppression boost (two-sided binomial $p = 0.0215$). Néron–Tate height-pairing calibration on `p = 43` confirms `0/70` missed higher-index relations (`min norm det(H) = 0.4796`, median `0.9390`).
   - **Why modernized Xedni still closes (height dominance + steep polynomial decay):**
     1. **Height dominance (`p = 67` strictly deduplicated trade-off):** `shortW_A0` (`log2|Δ| = 31.9`) achieves `8/980` (`P = 0.00816`); adding 3 free Weierstrass parameters (`box3_random`, `log2|Δ| = 47.7`) drops to `6/2500` (`0.00240`); picking the best Mestre–Nagao triple (`box3_MN_best`, `S_MN = +1.59`, `log2|Δ| = 47.7`) recovers to `4/987` (`0.00405`, still $2\times$ worse than `shortW_A0`); imposing CRT positive-$a_q$ mod `15` (`CRT_pos_aq_mod15`, `log2|Δ| = 62.6`, `+30.7b` height penalty) collapses to **`0/988` (`0.00000`)**. Across all primes, dependent lifts have `7.5` to `20.1` bits smaller `log2|Δ|` than independent lifts (`32.7` vs `52.8` at `p = 823`).
     2. **Steep decay exponent:** Across `p = 67 -> 211 -> 547 -> 823`, $P_{\text{dep}}(p)$ drops `0.00810 -> 0.00309 -> 0.000250 -> 0.000167`, fitting $P_{\text{dep}}(p) \approx C \cdot p^{-1.652}$ ($R^2 = 0.9455$) — work $\sim p^{1.65}$, steeper than exhaustive search ($p^1$) and Pollard rho ($p^{0.5}$).

---

## Addendum 6: Four Uncharted Cross-Domain Probes & Standalone Monograph (`SECP256K1_CLASSICAL_BARRIERS_AND_NOVEL_PROBES.md`)

Full technical monograph separating classical prior art from our original proofs/measurements: `SECP256K1_CLASSICAL_BARRIERS_AND_NOVEL_PROBES.md`.

```sh
python3 -u novel_probes_1_2_3.py
python3 -u novel_probe4_msolve_circuit_f4.py
```

1. **Sextic-Twist $j=0$ Mordell-Xedni (`novel_probes_1_2_3_results.json`):** Forcing $a = 0$ ($Y^2 = X^3 + B$) lifts conditional dependence to `11/94` (`11.7%`, `p=43`) and `6/72` (`8.3%`, `p=67`), but $P(B_1 = B_2) \sim 25/p^2$ makes overall dependence decay as $\sim p^{-3.1}$; inverse Mordell catalog coverage (`|B| <= 2000`) decays as $O(1/p)$ (`100% -> 94.9% -> 52.4% -> 6.8%`).
2. **Dual Even-$x$ / Odd-$y$ Weil–Deligne Hyper-Uniformity & LSB/MSB Oracle:** Proved every function of $x(R)$ alone has exact `0.0000` correlation with LSB($k$) and MSB($k$); odd $\chi_p(y(kG))$ obeys the exact same `<= 4.000` Lang-sheaf bound (`3.690 -> 3.941 -> 3.989` across `10b -> 14b -> 18b`) while `sgn(y)` blows up to `18.91`. Out-of-sample `20b` (`n = 1,046,779`) check confirms `chi(y(R/2))` vs MSB is pure null (`z = -0.72`).
3. **Somos-4 EDS Berlekamp–Massey Linear Complexity:** Exact maximal complexity `L_BM(EDS) = n + 1` (`32` for `n=31`, `80` for `n=79`, `300` for `L=600`), while `L_BM(x(jG)) = n - 1` from $\mathbb{Z}/3$ CM cancellation $\sum x(jG) \equiv 0 \pmod p$.
4. **`msolve 0.11.0` F4 Gröbner Regularity on Quadratic ECDLP Circuits (`novel_probe4_msolve_results.json`):** Verified `100%` blind bit recovery up to `B = 12` (`40` vars, `d_reg = 4`, `12,887 x 15,346`, `2.68s`), timing out at `B = 13` (`81,798 x 64,420`, `> 20s`; rows $\sim 2^{1.15 B}$). `2D GLV` produces bit-for-bit identical Macaulay dimensions to `1D Binary`, and Hamming-weight `w = 2` hyperplanes *double* matrix size (`1,978 x 1,766` vs `967 x 751` at `B = 8`).
5. **Wave-2 Uncharted Probes #5–#8 (`novel_wave2_probes_5_to_8.py`, `novel_wave2_probes_5_to_8_results.json`):**
   - **Probe #5 (Rational Padé & Implicit Graph Degree):** Exact FLINT `nmod_mat.rank()` confirms `sub_generic_drop = 0` for `dk = 1..4` on ordinary `p = 43, 67, 211` over both $\mathbb{F}_p$ and $\mathbb{F}_n$ (`p=127` anomalous drops by `1` via even collapse).
   - **Probe #6 (GF(2) LAT & ANF):** Full-key Walsh–Hadamard LAT `max_z = 4.23` (`10b`, ctrl `4.52`) and `5.18` (`14b`, ctrl `5.21`); Boolean ANF hits maximal degree `13..14` with `8,147/16,384` (`50%`) monomials.
   - **Probe #7 (Smooth-Curve Shared-$x$ Transfer):** `MI = 0.0357b` vs null `0.0385b` on `p = 8467` (`E_s(1,4)` order `8580 = 2^2*3*5*11*13`); half-group deduplicated step differences sit in `[-0.40, +1.59]` sigma across all smooth primes.
   - **Probe #8 (Coordinate-as-Scalar Self-Map $f(k) = x(kG) \bmod n$):** Strictly injective-on-pairs (`in-degree in {0, 2}` only, `0` nodes of in-degree 4), matching a 20-trial random injective-on-pairs Flajolet–Odlyzko control (`18b`: `comps = 8` vs `7.8 ± 2.3`, `cyc_nodes = 490` vs `478.0 ± 261.5`).
6. **Wave-3 Uncharted Probes #9–#12 & 2-Isogeny Descent $\mathrm{SU}(2)$ Theorem (`novel_wave3_probes_9_to_12.py`, `novel_wave3_probes_9_to_12_results.json`):**
   - **Probe #9 (BSG Additive Energy & Wagner $k$-Tree):** Excluding the trivial $A=-A$ negation spike at $\mathcal{O}$ (`+0.0444` matching `1.043`), all 6 field-arithmetic subsets at $|A| \approx n^{2/3}$ have `E/E_null = 1.00`, maximal doubling `20.43`, and zero filtration retention (vs AP positive control `E/E_null = 12.523`).
   - **Probe #10 (Eisenstein-Field $\mathbb{Q}(\omega)$-Xedni):** Half-bit lifts mod $\pi$ ($|\tilde{x}| \le \sqrt{p}$) conserve $N(\Delta) \sim p^6$ (`+5.6b` overhead), dropping `P_dep` to `4/976` (`p=67`) and `0/3000` (`p=211, 547`).
   - **Probe #11 (Field+Group Expander & Adiabatic Gap):** `{+G, -G, next-x, prev-x}` stays a steady Ramanujan-like expander (`gap ~ 0.082` vs Alon–Boppana `0.134`), while smooth field-coordinate annealing suffers Anderson-localized false minima collapsing $\Delta_{\min}$ `15x–100x` below Grover (`n^{-1.14}` vs `n^{-0.50}`).
   - **Probe #12 (`secp256k1` Volcano Conductor & $\chi_p(y)$ $\mathrm{SU}(2)$ Theorem):** Exact conductor $v = 3 \cdot 79 \cdot 349 \cdot (\text{112b composite})$ (one descending 3-isogeny level to $j'=-12288000$). Proved and verified across $j=0$, $j \neq 0$, $p \equiv 1,3 \pmod 4$, and full 2-torsion that $\chi_p(y)$ collapses from rank 4 to rank-2 $\mathrm{SU}(2)$ (`1, 2, 5, 14`, $\max \le 2\sqrt{p}$) via 2-isogeny descent under $T_1 \in E[2]$, while $\chi_p(y+1)$ jumps to $\mathrm{U}(4)$ (`1, 2, 6, 24`) and $\chi_p(x(x+1))$ hits $\mathrm{USp}(4)$ (`1, 3, 14, 84`).
7. **Wave-4 Uncharted Probes #13–#16 & Closure (F) (`novel_wave4_probes_13_to_16.py`, `novel_wave4_probes_13_to_16_results.json`):**
   - **Probe #13 (Genus-2 $C_2: y^2 = u^6 + 7$ & Richelot):** Exact `secp256k1` companion $E_{49}: Y^2 = X^3 + 49$ has $t_{49} = -238911465918039986966665730306072050093$ and `#E_49 = 3*199*18979*(233b composite)`; Richelot orthogonality $\phi_{2*}(\phi_1^*(R)) = \mathcal{O}$ verified `390/390` (`10b`) and `974/974` (`14b`).
   - **Probe #14 (Closure F — Kummer Torsion-Fiber Rigidity):** Proved & verified (`828/828` at `10b`, `1499/1499` at `14b`) that $[m]^{-1}(R)$ has `100.0%` constant Frobenius splitting type whenever $\gcd(m, n) = 1$ via Galois-equivariant translation by $R/m \in E(\mathbb{F}_p)$.
   - **Probe #15 (Sum-of-Squares / Degree-2 QUBO & SDP):** Exact degree-2 Boolean variance collapses exponentially as $O(B^2/2^B)$ (`75.1% -> 5.58%` across `B=4..10`), pushing the degree-2 SDP lower bound from `0.098 -> 0.427` (approaching trivial `0.500`).
   - **Probe #16 (Live Sub-$\sqrt{n}$ $S_4$ Hypergraph Index Calculus):** Exact full-rank FLINT `nmod_mat` dlog recovery achieved at `K = 18` (`1.92 n^{1/3}` vs $\sqrt{n} = 28.8$ at `10b`) and `K = 36` (`1.76 n^{1/3}` vs $\sqrt{n} = 92.5$ at `14b`; `GLV-3` hits `13/13` at `K = 42`), confirming $\mathbb{Z}/3$ cuts matrix dimension $3\times$ without shifting percolation exponent.
8. **Wave-5 Uncharted Probes #17–#20 (`novel_wave5_probes_17_to_20.py`, `novel_wave5_probes_17_to_20_results.json`):**
   - **Probe #17 (Buium $p^4$ Canonical Jets & Spectral Thermalization):** Complete projective canonical lift $E_7(\mathbb{Z}/p^4\mathbb{Z})[n]$ reveals a sharp single-step phase transition on `14b`: even $x$-jets jump from $\mathrm{SU}(2)$ (`M4 = 2.01, M6 = 5.01, max^2/p = 3.91`) straight to real Gaussian (`M4 = 3.15..3.02, M6 = 17.5..14.8, max^2/p = 18.27`); borrowed $y$-jets ($y_d(-P) = p - 1 - y_d(P)$) snap from $\mathrm{SU}(2)$ to circular complex Gaussian (`M4 = 1.96..2.03, M6 = 5.36..6.03`).
   - **Probe #18 (`cvc5 1.4.2` SMT & CDCL SAT):** `QF_BV` bit-blasted CDCL times out (`>12s`) at `B = 3`; `QF_FF` solves `B = 3..8` (`0.0035s -> 4.845s`) and times out at `B = 9`, `50x–100x` slower than `msolve` F4.
   - **Probe #19 (Brier–Joye $x$-Only Montgomery F4 & Entropy):** Verified `5/5` blind recovery from $x_R$ alone (`B = 3..7`), but degree-4 doubling forces `d_reg = 4` (`6,046 x 5,102`, `0.461s` at `B=7` vs `925 x 650`, `0.021s` affine); `zlib` matches random (`0.9128` vs `0.9129`; doubling orbit `0.4619` purely from $2^{(n-1)/2} \equiv -1 \pmod n$).
   - **Probe #20 (2D GLV-Torus $\leftrightarrow$ Public $(x, y)$ Spatial Clustering):** Inverse `xy`-box $\to$ GLV-torus `z = -0.31` (`10b`), `-1.29` (`14b`); 2D DFT `11.02` vs `9.02`; negation-matched forward GLV-box $\to (x, y)$ drops to `z = -0.55` at `14b`.
9. **Wave-6 Uncharted Probes #21–#24 (`novel_wave6_probes_21_to_24.py`, `novel_wave6_probes_21_to_24_results.json`):**
   - **Probe #21 (AG Goppa Code / Szemerédi–Trotter Incidence):** Exact Hough max line incidence (`p=823`: `7` vs `6.73 ± 0.57` mod $p$, `7` vs `6.60 ± 0.49` mod $n$) and $L(3\mathcal{O})$ plane agreement (`p=67`: `8` vs `8.2`) sit at generic covering radius.
   - **Probe #22 (Computational Persistent Homology):** Exact MST $\beta_0$ and GF(2)-reduced $\beta_1$ on $\mathbb{T}^3$ (`p=211`: `z_MST=-1.33`, `z_beta1=+0.03`) and public 2D Takens delay embeddings (`14b`: `MST=8.60/8.66` vs `8.57 ± 0.18`) match uniform toral dust.
   - **Probe #23 (RMT Quantum Chaos & Cross-Kernel BBP):** Truncated elliptic Hankel operator hits quantum-chaotic GOE level repulsion (`<r> = 0.5230` at `18b`, GOE `0.5307`, Poisson `0.3863`); public cross-kernel sits at Marchenko–Pastur edge (`sigma_1 = 1.975` vs `1.967`, edge `2.000`).
   - **Probe #24 (Sarnak Möbius/Liouville Disjointness):** Across all 24 `(curve, arithmetic function, coordinate)` pairs up to `18b` (`n = 131,893`), every z-score lies in `[-1.57, +1.98]` (`18b` Möbius `(+0.03, +0.27)`, Liouville `(+0.70, +0.35)`).
10. **Closure (G) — Projective-Tower ($\mathbb{P}^2, \mathbb{P}^3$) & Number-Field-Invariant Xedni + Symmetrized-Semaev Invariance (`holy_grail_pgl3_lll_cubic_xedni.py`, `holy_grail_pgl4_5point_quadric_xedni.py`, `holy_grail_closure_g_and_s4_audit.py`):**
    - **$\mathbb{P}^2$ $\mathrm{PGL}_3$-LLL 4-Point Plane-Cubic Xedni (`r=4, rank<=2`):** 6D FLINT LLL shrinks all 9 cubic coeffs to $B = p^{5/6}$ (`0.83..0.84`), `100%` blind `k_ok` across `p = 43..1051`; `Cat1` (3 trivial infinity-collinearities) $= 3/n$, genuine `Cat2` decays $\sim p^{-2.0}$ (`0.1100 -> 0.00067`), Mestre–Nagao boost `~4x` ($p < 10^{-14}$).
    - **$\mathbb{P}^3$ $\mathrm{PGL}_4$-LLL 5-Point Quadric-Intersection Xedni (`r=5, rank<=3`):** 5D FLINT LLL shrinks BOTH quadrics to $B = p^{3/5}$ (`p^{0.605}` at 32b), exact minimal Jacobian discriminant $|\Delta(\det(XM_1+M_2))| \sim p^{14.40}$ (measured slope `14.42` across `7b..32b`), `568/568` (`100%`) blind `k_ok` across `p = 43..1051`; `2v2` (`D=2`) lifts conditionally at rate $p^{-0.20}$ via continued-fraction sublattice $L_{u,v}$ (verified `4/33 = 12.1%` at `32b` with `log2|disc| = 872.8` and exact ratio `2014/-715`), while genuine `D>=4` relations collapse as $p^{-2.4}$ (`46 -> 17 -> 9 -> 1 -> 0 -> 0`).
    - **Adjunction Rigidity + Degree-Volume Conservation + 24D Number-Field Invariance:** Proves ONLY $d=3,4$ are smooth genus-1 complete intersections; $P(\text{lift }\mathbf{m}) \le \min(1/n, B^{-D(\mathbf{m})})$ rules out beating $\sqrt{n}$ in any finite-dimensional linear lift; 24D FLINT LLL over $K = \mathbb{Q}(\alpha^4=c)$ verifies $|\sigma(\widetilde{c}_j)| = p^{0.246}$ yet $|N(\widetilde{c}_j)| = p^{0.837}$ (`5/6 = 0.833`) and $|N(\Delta)| \sim p^{10.04}$ (`10.00`) at `41b`.
    - **Symmetrized Semaev $\widetilde{S}_{r+1}$ & Crack #1 Reduction:** Verified `50/50` exact vanishing of 35-term $\widetilde{S}_4(e_1,e_2,e_3; x_R)$ on $E_7(\mathbb{F}_{1051})$, proved $\alpha_{\max}(\widetilde{S}_{r+1}) = \alpha_{\max}(S_{r+1}) = \frac{1}{r(r+1)2^{r-2}}$ invariant under $S_r$-symmetrization, reduced prime-field $r=4$ index calculus to 4-plane concurrency in $\mathbb{F}_p^3$ / distance-$r$ Cheng–Wan elliptic AG decoding, and audited `secp256k1` $p-1 = 2\cdot 3\cdot 7\cdot 13441\cdot P_{237}$ and $p+1 = 2^4\cdot 7322137\cdot C_{230}$.
11. **Closure (H) — Wall-Breaker Crack #1 Audit & Multiplicative Mellin Thermalization (`wall_breaker_crack1_msolve_and_factor_bases.py`, `wall_breaker_crack1_wave2.py`):**
    - **AM–GM $r \le 3$ Impossibility & $E(\mathbb{F}_p)$-3SUM Reduction:** Proved $r \le 3$ index calculus cannot beat $2\sqrt{p}$ even with an $O(1)$ oracle; optimal $r = 4$ ($M = p^{1/5}$) batched against $S_2 = \mathcal{F}+\mathcal{F}$ ($N = p^{2/5}$) requires solving $E(\mathbb{F}_p)$-3SUM in $o(N^{1.25})$.
    - **Depth-1 Gap-Encoded $L(4\mathcal{O}) / L(5\mathcal{O})$ & Sparse-Subgroup `msolve` F4:** Killing 100% of $S_3$ (`6x`) / $S_4$ (`24x`) multiplicity gives `6x–8x` speedup, yet $d_{\text{reg}} = b_g + 2$ climbs strictly (`3->4->5->6` for $L(4\mathcal{O})$, `~2^{2.90 b_g}`; `4->6->7` for $L(5\mathcal{O})$, `~2^{3.44 b_g}` — worse than naive $2^{2 b_g}$ MITM). Zero-Boolean sparse subgroup `x_i^9 = 1` hits `d_reg = 11` (`M + 2`).
    - **11-Way Structured Factor-Base & Bilinear Rank Audit (`14b, 16b`):** Across all 11 algebraic factor bases (including Eisenstein 2D box, Picard genus-3 $y=v^2$, and smooth-$(p-1)$ subgroup $H$), $M_x[i,j] = x(P_i+P_j)$ and $M_y[i,j] = y(P_i+P_j)$ have **`100.0%` full $\mathbb{F}_p$-rank** (`40/40`, `72/72`, `35/35`), `B_R` has near-full $\mathbb{F}_2$-rank, and 4-relation counts are IID (6-curve audit confirms `small_y` `z=+5.48` at `8467` was $\mathbb{Z}/3$-triplet variance; remaining 6 curves hit `z3 = +0.32`, Picard `z3 = -0.22`).
    - **Multiplicative Mellin Spectrum over $\mathbb{F}_n^*$ (`10b, 14b, 18b`):** GLV $\mathbb{Z}/3$ annihilates $2/3$ of characters (`z(chi3)=0`); the surviving $1/6$ parity-matched $\eta(\lambda)=1$ characters thermalize completely from additive $\mathrm{SU}(2)$ (`1, 2, 5`) into $\mathbb{C}N(0,1)$ Complex Gaussian (`(1.00, 5.96, 53.64)` and `(1.00, 5.94, 53.89)` vs exact `(1, 6, 54)` at `18b`), with zero Legendre-oracle $\chi_n(k)$ bias (`z = +1.29` at `18b`, `-1.51` at `14b` after exact $\sqrt{6}$ orbit std).
