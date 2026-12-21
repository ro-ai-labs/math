# Explicit Cellular Hecke Cohomology on $\mathrm{SL}_4(\mathbb{Z})$, Finite-Precision $3$-Adic Lifts, and Trace-Free Recognition of Quartic CM Units

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3, directed by Mihai Cvasnievschi  
**Date:** December 2026  
**Status** · The arithmetic and original cellular checks run in this package. The new comparison at precision 11 uses the adjacent Paper 18 package.
*Provenance notice:* Co-developed and verified using Gemini 4 Neon and OpenAI GPT Astra 6.3 under the direction of Mihai Cvasnievschi, and distributed for repositories and venues accepting AI-authored or AI-assisted proofs. For conventional journals with human-only authorship policies, Mihai Cvasnievschi serves as the accountable corresponding human author and this attribution is retained as a full AI-assistance disclosure.

**Companion result.** [Paper 18, Sections 7–8](../18-sl4-finite-certification-overconvergent-lifts/README.md) proves that the last $1/3$ transfer denominator is necessary with the lower transfers fixed. It also explains the zero-hit search at precision 10 for the original cutoff-$12$ periods. The corrected infinite periods recover both classes at precisions 10 and 11. This paper retains its original finite data throughout.

## Arithmetic results and the two new fields

[Sections 7–8](sl4_overconvergent_quartic_class_fields.pdf#page=18) ask which units can occur, how many fields admit them and whether the cellular period recovers the classical Brumer–Stark divisor.

- [Theorem 7.1](stickelberger.tex) determines the arithmetic exponent $4h(K(i))$ for the six fields with the stated conventions. The first four have exponent 8. The [predictions](results/prospective_predictions.json) for two further fields were recorded locally before integration. Both prefer the class-number rule modulo $3^{11}$ and exclude the constant rule modulo 9. The [companion calculation](../18-sl4-finite-certification-overconvergent-lifts/README.md#reproducibility) supplies the corrected cellular periods.
- [Theorem 7.2](global_units.tex) gives [all 168 fields](results/global_units.json), without a discriminant cutoff, for $S_4$ quartics inert at 3 with a norm-one element in $K(i)$ of divisor $\mathfrak P/\bar{\mathfrak P}$. Exactly 116 admit the dyadic norm character in Taylor coordinates and 50 do so with the order maximal at two.
- [Theorem 7.4](frobenius_plane.tex) classifies Frobenius orbits of the projected logarithms and gives 504 numbers linearly independent over $\overline{\mathbb Q}$. The [sextic resolvent calculation](resolvent_index.tex) gives minimum valuations 1, 2 and 4 in 7, 83 and 78 fields.
- [Theorem 8.1](field_count.tex) counts fields of every even degree $2m\ge4$ with symmetric Galois group and a prescribed least valuation $e$ for a fixed imaginary quadratic base change and odd prime $p$ inert in both fields. The error is $O_{F,m}((p^e)^{m^2-1/2}\log(2p^e))$. The [local factors](local_density.tex) can be computed exactly, even for $p\mid m$. For $\mathbb Q(i)$ and $e=1$ the quartic count is asymptotic to $\pi(2+\sqrt 2)p^4/3$ as $p\equiv3\bmod4$ grows.

The new proofs are on paper. The programs check finite data and identities. The original Lean audit has unchanged scope. The equality between the cellular period and the signed logarithm at all precisions remains conjectural.

## Original cellular results

1. **Miracle Level $\Gamma = \Gamma_{1,1,2}(2) \cap \Gamma_0''(3) \subset \mathrm{SL}_4(\mathbb{Z})$ and Exact Over-$\mathbb{Q}$ / Over-$\mathbb{Z}$ Cohomology (Layers 1 & 2):**
   - Index $[\mathrm{SL}_4(\mathbb{Z}) : \Gamma] = 105 \times 40 = 4{,}200$, quadratic character $\varepsilon(g) = (-1)^{g_{10}}$ descending to the image of $\Gamma_{1,1,2}(2)$ in $\mathrm{PSL}_4(\mathbb{Z})$, and $27$ balanced even left-coset Hecke representatives $\tilde{k}_{a,b,c} \equiv I_4 \pmod 2$ ($\det = 27$) with proved double-coset decomposition, existence, uniqueness, and mod-$2$ character preservation (`Paper17.hecke_decomp_exists_unique`).
   - Pascal Taylor-basis conjugation embeds the norm-$1$ units of every monogenic quartic order $\mathbb{Z}[\alpha]$ possessing an $\mathbb{F}_2$-rational repeated root into $\Gamma_{1,1,2}(2)$ (`Paper17.taylor_basis_embedding`).
   - On Ash's $6$-dimensional well-rounded retract $W_4$ ($[2,2,2,4,4,3,1]$ $\mathrm{SL}_4(\mathbb{Z})$-orbits for $k = 0,\dots,6$, constructed deterministically with unique lexicographic stabilizer canonicalization `canonicalize_rep` regression-tested on orbit-$17$ ordering schedules, and with the $9$ core CPU artifacts from `w4_complex.pkl` through `sl4_p3_112_primitive_period.pkl` verified SHA-256-identical across `PYTHONHASHSEED=1` and `999999`), exact over-$\mathbb{Q}$ cycle--cocycle certificates (published as $7\times 7$ rational matrices in `results/paper17_exact_witnesses.json.gz` with a priori row-sum bounds $B_{\mathrm{row}} = 80{,}039{,}424, 26{,}725{,}632$ and live over-$\mathbb{Z}$ descent replay across all four certificates $\{\mathrm{orig}, \mathrm{v1}\} \times \{1{,}000{,}003, 1{,}000{,}033\}$) prove:
     - $H^2(\Gamma_{1,1,2}(2), \mathbb{Q}; \varepsilon) = 0$ and $\dim H^3(\Gamma_{1,1,2}(2), \mathbb{Q}; \varepsilon) = 2$ (dims $(20, 59, 79, 43)$, ranks $(17, 42, 35)$), resolving all lower-level equivariant rational regularization ambiguity;
     - $\dim H^3(\Gamma, \mathbb{Q}; \varepsilon) = 7$ (surviving dims $2{,}152 / 2{,}584 / 1{,}503$, ranks $1{,}431 / 1{,}146$), exact characteristic polynomial
       $$P_U(X) = X^7 - 61 X^6 + 1077 X^5 - 3393 X^4 - 26541 X^3 + 55161 X^2 + 150903 X - 177147 = (X-1)(X-3)(X+3)^2(X-9)(X-27)^2,$$
     - $\operatorname{rank}_\mathbb{Q}(U_3'' - 27) = 5$, exact trace isomorphism $\operatorname{Tr}_3'' : \ker(U_3'' - 27) \xrightarrow{\sim} \operatorname{im}(\operatorname{Tr}_3'')$ ($\operatorname{rank}((U_3'' - 27)\operatorname{Tr}_3'') = 2$, $\operatorname{rank}[\operatorname{Tr}_3'';\, U_3'' - 27] = 7$), unique slope-$0$ line $\dim(\ker(U_3'' - 1) \cap \ker(\operatorname{Tr}_3'')) = 1$, and unique cochain fixed line ($\operatorname{rank}(A) = 2{,}583$, $\operatorname{rank}(A D_2) = 1{,}431$).
   - Direct over-$\mathbb{Q}$ solution of the pinned $2{,}584$-variable fixed-point system (`src/sl4_exact_rational_seed.py`) yields an exact rational fixed seed with common denominator of bit-length $1{,}513$ ($\gcd(\operatorname{den}_\mathbb{Q}, 3) = 1$), verified over $\mathbb{Z}$ against $D_3$, both $U_3''$ transfers, and $Z\operatorname{Tr}_3''$, agreeing identically with the cold mod-$3^{24}$ seed $\Phi_0^*$ on all $2{,}584/2{,}584$ coordinates.
   - Unconditional over-$\mathbb{Z}$ Smith normal form of $D_2$ proves
     $$H^3_{\mathrm{cell}}(W_4/\Gamma, \mathbb{Z}; \varepsilon) \cong \mathbb{Z}^7 \oplus (\mathbb{Z}/2\mathbb{Z})^{17} \oplus (\mathbb{Z}/4\mathbb{Z})^4 \oplus \mathbb{Z}/16\mathbb{Z} \oplus (\mathbb{Z}/3\mathbb{Z})^3$$
     (invariant factors $[2^{17}, 4^2, 12^2, 48]$) and global content $576 = 2^6 \cdot 3^2$ for $[\Psi_{\mathrm{prim}}]$, fixing the cold-build canonical lattice period $\Omega_{\mathrm{true}} \equiv 269{,}510{,}577{,}936 \pmod{3^{24}}$ ($\Omega_{\mathrm{true}} = 3^{1} u_\Omega$, $u_\Omega \equiv 89{,}836{,}859{,}312 \pmod{3^{23}} \equiv 27{,}074{,}740{,}094 \pmod{3^{22}}$) verified across all $1{,}153$ saturated integral $3$-cycles via unimodular FLINT row-HNF.
2. **Conditional $P_3$-Equivariant $4$-Cell Denominator Reduction & Weighted-Filtration $3$-Adic Lifts (Layers 1, 2 & 3):**
   - Eliminates all $1/9$ poles from the $27$-branch $\Gamma_0''(3)$ transfer $\tau_3$ across all 15 bad branch-orbit representatives (covering 22 of $1{,}242$ individual slots, with all $15$ distinct sparse $X$-witnesses exported and independently verified in `--check-spectrum`), lowering $\max v_3(\operatorname{den}\tau_3)$ from $2$ to $1$ (958{,}559 $\to$ 942{,}283 terms, $\operatorname{lcm}\operatorname{den}$ 4{,}608 $\to$ 1{,}536, $v_3 = -2$ entries 85{,}761 $\to 0$) and establishing the input-degree contraction bound $v_3(U_{d,j}) \ge j - 1$ (`Paper17.kTilde_mul_gamma_D3_conj_cols_div3`).
   - Defines the weighted filtration $\operatorname{Fil}^M \mathcal{D} = \{\mu : v_3(\mu_{\mathbf{j}}) \ge M - |\mathbf{j}|\}$ on the continuous $\mathbb{Z}_3$-dual of the integral Tate algebra $\mathbb{Z}_3\langle z_1, z_2, z_3\rangle$, proves $\Delta_3$-stability, distinguishes the three-stage streamed operator $S_M$ from the directly composed operator $D_M$ (proving the sharp bound $v_3((S_M - D_M) X) \ge M + 3$ on stored arrays $X = 3^4\Phi$), and records exact mod-$3^{24}$ GPU lifts at four cutoffs $M \in \{8, 9, 10, 12\}$ ($D = 120, 165, 220, 364$): streamed $S_M$ residual 22/24 scaled (17 unscaled), directly composed $D_M$ residuals $(11, 12, 13, 15)/24$ scaled ($(6, 7, 8, 10)$ unscaled), measured filtered depths $(6, 6, 9, 12)$ for $\delta^3(3\Phi)$ and $(8, 8, 10, 12)$ for stabilizer equivariance, plus pairwise inter-cutoff retained-moment difference valuations.
   - Publishes the compressed $M = 12$ moment array (`results/Phi_M12_cert.npz`, ~5--6 MiB), enabling CPU-only independent recomputation of deg-$0$ seed specialization, streamed $S_{12}$ residual, directly composed $D_{12}$ orbit-$1379$ col-$1$ regression (checked via both C composition and pure-Python integer multinomial expansion), all $1{,}719$ filtered $\delta^3(\Phi)$ defects, and all $4{,}338$ non-identity stabilizer defects via `verify_paper17.py --check-lifts`.
3. **Four Retrospective Benchmark $S_4$ Quartic Orders, Homology Controls, and Exhaustive $4$D Trace-Ellipsoid Certification (Layers 2 & 3):**
   - Certifies unconditionally without floats across `D16448`, `D99584` (index-$4$ ring-class order inside $D_K = 6{,}224$, full $4$-column basis change with $2T^{-1}$ integral), `D80672` ($2 = \mathfrak{p}_1^2 \mathfrak{p}_2^2$, $\mathfrak{p}_2$ proved inert via $Z^2 + Z + 1$), and `D50432` (shifted double root $r \equiv 1 \pmod 2$): Galois $S_4$, Sturm $4/4$ real roots, Round-$2$ maximality, FLINT HNF local dyadic conductors ($\mathfrak{p}_2^2\infty$, $\mathfrak{p}_2^4\infty$, $\mathfrak{p}_1^2\infty$, $\mathfrak{p}_2^2\infty$), pure-integer convex-trace full positive-unit generation on all $5$ orders (including $[\mathcal{O}_{K,+}^\times : \mathbb{Z}[\alpha]_+^\times] = 4$ on `D99584`), and exact Sturm/interval oriented regulator signs $\operatorname{sgn}(R_{\mathrm{or}}) = (-1, +1, -1, +1)$.
   - Normalized by $\Omega_{\mathrm{true}}$ at rigorously bounded precision $K_{\mathrm{out}} = 12$, $M = 12$ torus integrals match $- 8\,\operatorname{sgn}(R_{\mathrm{or}})(1-\sigma)\log_3(u)$ directly at the prescribed sign to $B_3 = 9$ ternary digits (93 matched post-valuation ternary digits summed over the $12$ trace-free coordinates across the four fields) and pass **three separately constructed, pairwise distinct homology fillings** (`G1sq` $\det=+2$, a degree-$2$ cover; `shear12` $\det=+1$; `swapshear12` $\det=-1$; all lying on the same rank-$1$ determinant line in $H_3(E, \mathbb{Z})$ and verified pairwise distinct modulo sign from $\pm T$ and from each other) plus **one exact sign-negation control** (`swap12`, $T' = -T$) on `D16448`.
   - At release precision $B_3 = 9$, the zero-float **Exhaustive $4$D Trace-Ellipsoid Recognition Theorem** ($e = 1$, $c^T G_{\mathcal{O}_K} c < 144$ over full maximal orders $\mathcal{O}_K$: $773, 1{,}287, 357, 431$ points) proves unconditionally that *exactly two* irreducible palindromic degree-$8$ polynomial classes modulo $Y \mapsto -Y$ match each supplied vector: precisely $\{P_8(u), P_8(iu)\}$ (sensitivity: $B_3 = 4,\dots,9$ all give $2$ classes in every field; $B_3 = 10$ gives $0$ in every field).
4. **Quartic Signature Vanishing-Order and Unit-Rank Dichotomy (Layer 1):**
   - Proves that among quartic signatures $(r_1, r_2)$ with $r_1 + 2 r_2 = 4$, $(4, 0)$ is uniquely characterized by both $r_2 + 1 = 1$ and totally positive unit-torus degree $r_1 + r_2 - 1 = 3$ inside the $6$-dimensional retract $W_4$.
5. **Open comparison.** The lift and truncation estimates are proved in Paper 18. Identifying the normalized cellular class with the arithmetic divisor and explaining its orientation still require a proof. Its relation to the torus-bundle Eisenstein class of Roset and Xu is open.

## Directory Layout

- `sl4_overconvergent_quartic_class_fields.tex` / `.pdf` — Main text and PDF. Build the TeX from this directory so the included sections are available.
- `verify_paper17.py` — Standalone zero-float multi-mode verifier (`--check`, `--exact-only`, `--write-results`, `--check-geometry`, `--check-spectrum`, `--check-saturation`, `--check-lifts`, `--check-integrals`, `--check-all`, `--cache-dir`, `--all-tori`, `--use-repo-pylibs`).
- `requirements.txt` & `requirements-lock.txt` — Portable minimum requirements and exact tested environment lock.
- `results/paper17_summary.json` — Provenance-tagged zero-float canonical summary JSON (`paper17.v4`, no wall-clock timings; cryptographically embeds the SHA-256 digests of `results/Phi_M12_cert.npz` and `results/paper17_exact_witnesses.json.gz` [compressed and decompressed]).
- `results/paper17_exact_witnesses.json.gz` — Zero-float, timing-free exact witness archive (`paper17.witnesses.v4`: 31-entry SHA-256 manifest covering all $30$ cold cache files plus `results/Phi_M12_cert.npz`, `prep_v1_fp` & $45$-key `prep_v1_complete_fp`, $7\times 7$ rational matrices `U_H_Q` & `T_H_Q`, a priori row-sum bounds, all $15$ distinct pole-reduction witness summaries, exact over-$\mathbb{Q}$ fixed-seed summary, $M \in \{8, 9, 10, 12\}$ streamed $S_M$ & directly composed $D_M$ residuals + orbit-$1379$ regression, lift defect arrays, measured filtered depths, pairwise inter-cutoff differences, and $8$-torus evaluations across all $4$ cutoffs at prescribed sign and bounded `K_out`).
- `results/Phi_M12_cert.npz` — Compressed $M = 12$ moment array ($2{,}726 \times 364$ mod $3^{24}$, `allow_pickle=False`, ~5--6 MiB) for CPU-side independent verification of deg-$0$ specialization, streamed $S_{12}$ and composed $D_{12}$ orbit-$1379$ residuals, $\delta^3$, and stabilizer defects.
- `src/` — Complete portable Linux C+OpenMP (shared pre-processing CSR/branch/component validator enforcing `M_sub <= 3`, `D_sub <= 10`, exact $27$ branches per orbit, `tau_wt in [0, 39]`, `tau_oit in [0, 3]`, integer return statuses checked at all Python call sites, `apply_composed_U3_orbits_mod3k`, compile-time AVX-512IFMA or `-mno-avx512ifma` scalar fallback), CUDA, and Python pipeline (zero hardcoded developer paths; configurable via `SL4_CACHE_DIR`, `SL4_LIB_DIR`, and `SL4_RESULTS_DIR`; atomic `.tmp` + `os.replace()` cache writes across all builders; strict $11$-key LU metadata validation against recomputed `prep_v1_fp`; separate non-hashed `.timing.json` run logs).
- `lean/` — Standalone Lean 4.36.0 package (`paper17` / `Paper17`, $5$ modules, $76$ explicit named theorems, $29/29$ `rfl`-pinned ordinary `.defnInfo` public definitions checked against an explicit $7$-entry compiler-auxiliary allowlist in `scripts/Audit.lean` [aggregate counts of $197$ namespace theorems and $261$ imported declarations are descriptive; `opaque` or unlisted auxiliary theorem declarations outside the manifest are not frozen], exit-code-gated wrapper `scripts/run_audit.sh`, clean-baseline + $7$-mutation harness `scripts/test_mutations.sh`, and axioms strictly in `[propext, Classical.choice, Quot.sound]`).

## Companion Auxiliary CPU Replay Archive

Because the $30$ primary cold-cache binary files total $\sim 867\text{ MB}$ uncompressed (too large for the lightweight Git preprint tree), they are packaged into a deterministic companion release archive external to the Git tree and keyed identically to the $31$-entry SHA-256 manifest in `results/paper17_exact_witnesses.json.gz`:

- **Archive filename / version:** `paper17_cold_v4_cpu_replay.tar.gz` (`paper17-cold-v4`, companion release asset / local snapshot)
- **Compressed size:** `104,292,306` bytes (`30` cold-cache files matching all $30$ cold-cache SHA-256 entries in `results/paper17_exact_witnesses.json.gz`)
- **Archive SHA-256:** `89821f3727e4a3dbe900dcbaff7d2807601ee6899589274e3c8438284c4a8e80`

## Hardware, OS, and Toolchain Requirements

- **Standalone verification (`--check` / `--exact-only`) & Lean audit:** Linux/macOS/WSL, Python `3.10.12`, `python-flint==0.9.0` (FLINT `3.6.0`), `numpy==1.21.5`, `< 1 GB` RAM, `~2 s` runtime (zero GPU required).
- **CPU-side deep cache & lift/defect replay (`--check-all --all-tori`):** Linux, GCC `11.4.0` (`-O3 -fopenmp -shared -fPIC`; compile-time AVX-512IFMA with `-march=native` or portable bit-identical scalar C with `-mno-avx512ifma`), `~8 GB` RAM (`~7 GiB` peak RSS during `--check-spectrum` operator assembly), `~20--25 min` runtime (zero GPU required).
- **Full from-scratch cold rebuild + GPU lifts ($M \in \{8,9,10,12\}$):** Linux with `fork` multiprocessing (`~16` CPU cores, `~32 GB` RAM, `~10 GB` temporary disk for `lu_dL2` cache) and an NVIDIA GPU with $\ge 16$ GB VRAM (tested on RTX 4090, CUDA `nvcc -O3 -arch=sm_89`).

## Clean Standalone Reproduction

```bash
set -euo pipefail

# 1. Install Python dependencies (use requirements-lock.txt for exact tested versions)
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements-lock.txt

# 2. Fast standalone zero-float verification (~2s, no binary caches or GPU required)
python3 -B verify_paper17.py --check
# (Use --exact-only to skip the optional LLL heuristic diagnostic; in the parent workspace without a venv, pass --use-repo-pylibs.)

# New arithmetic, classification, density and prediction checks
python3 -B verify_stickelberger.py
python3 -B verify_global_units.py
python3 -B verify_resolvent.py
python3 -B verify_field_count.py
python3 -B verify_local_density.py
python3 -B prospective_fields.py

# Evaluate rho for p=3, half-degree m=3, phase order 4
python3 -B verify_local_density.py 3 3 4

# 3. Lean 4.36.0 exit-code-gated audit (76/76 theorems, 29/29 .defnInfo pins, 7-entry allowlist) & 7-mutation suite
bash lean/scripts/run_audit.sh
# Optional negative-control suite (isolated /tmp copy; requires clean baseline + 7/7 mutations rejected):
# bash lean/scripts/test_mutations.sh

# 4a. CPU-only primary-data replay from the companion 30-file archive (ZERO GPU / CUDA required!)
gcc -O3 -march=native -fopenmp -shared -fPIC -o src/libsl4_fast_mod3k.so src/sl4_fast_mod3k.c
# (For non-AVX-512 CPUs, omit -march=native or add -mno-avx512ifma; verified bit-for-bit identical.)
export SL4_LIB_DIR="$PWD/src"
export SL4_CACHE_DIR="$PWD/.cache_replay"
export PYTHONHASHSEED=1
mkdir -p "$SL4_CACHE_DIR"
# Verify companion archive SHA-256 (89821f3727e4a3dbe900dcbaff7d2807601ee6899589274e3c8438284c4a8e80) and unpack the 30 cold files into $SL4_CACHE_DIR:
tar -xzf /path/to/paper17_cold_v4_cpu_replay.tar.gz -C "$SL4_CACHE_DIR"
python3 -B verify_paper17.py --check --check-all --cache-dir "$SL4_CACHE_DIR" --all-tori

# 4b. Optional: complete from-scratch GPU+CPU cold rebuild into an EMPTY cache + STAGED results directory
#     (preserves published results/ and halts on any diff/cmp mismatch under set -euo pipefail!)
nvcc -O3 -arch=sm_89 --shared -Xcompiler -fPIC -o src/libsl4_cuda_mod3k.so src/sl4_cuda_mod3k.cu
rm -rf .cache_rebuild .staged_results && mkdir -p .cache_rebuild .staged_results
export SL4_CACHE_DIR="$PWD/.cache_rebuild"
export SL4_RESULTS_DIR="$PWD/.staged_results"

python3 src/scout_sl4_cohom.py
python3 src/sl4_w4_engine.py
python3 src/sl4_ryshkov_morse.py
python3 src/sl4_build_tau3_p3.py
python3 src/sl4_fix_tau3_v1.py
python3 src/sl4_p3_112_prep.py
python3 src/sl4_p3_112_prep_v1.py

# Exact over-Q spectrum certificates on BOTH transfers and TWO primes (writes 4 distinct files)
for prime in 1000003 1000033; do
  for transfer in sl4_tau3_G0dbl_p3.pkl sl4_tau3_G0dbl_p3_v1.pkl; do
    python3 src/sl4_u3_spectrum_112.py --prime "$prime" --tau3 "$SL4_CACHE_DIR/$transfer"
  done
done

# Target-independent lattice period, over-Z SNF saturation, and direct over-Q pinned fixed-seed certificate
python3 src/sl4_primitive_period.py
python3 src/sl4_exact_saturation.py
python3 src/sl4_exact_rational_seed.py

# GPU LU (d_L=1 11-key metadata + d_L=2 11-key metadata & lifts across M=8, 9, 10, 12; separate .timing.json logs)
SL4_NO_SAVE_LU=1 python3 src/sl4_gpu_lift_v1.py --dL 1 --lu-only
python3 src/sl4_gpu_lift_v1.py --dL 2 8 9 10 12

# Cold 8-torus construction (4 fields + 3 distinct homology fillings + 1 sign control) & multi-cutoff evals
python3 src/sl4_build_p3_tori.py
for M in 8 9 10 12; do python3 src/sl4_p3_112_eval.py "$M"; done
python3 src/sl4_zero_cal_blind_synth.py 12 9
python3 src/sl4_export_witnesses.py
# Compare staged regeneration byte-for-byte against preserved reference release in results/
diff -q <(gzip -dc .staged_results/paper17_exact_witnesses.json.gz) <(gzip -dc results/paper17_exact_witnesses.json.gz)
cmp .staged_results/Phi_M12_cert.npz results/Phi_M12_cert.npz
python3 -B verify_paper17.py --check --check-all --cache-dir "$SL4_CACHE_DIR" --all-tori

# 5. Compile PDF (three passes, 0 warnings, 0 overfull/underfull boxes)
pdflatex -interaction=nonstopmode sl4_overconvergent_quartic_class_fields.tex
pdflatex -interaction=nonstopmode sl4_overconvergent_quartic_class_fields.tex
pdflatex -interaction=nonstopmode sl4_overconvergent_quartic_class_fields.tex
```
