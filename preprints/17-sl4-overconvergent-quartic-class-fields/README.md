# Explicit Cellular Hecke Cohomology on $\mathrm{SL}_4(\mathbb{Z})$, Finite-Precision $3$-Adic Lifts, and Trace-Free Recognition of Quartic CM Units

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3, directed by Mihai Cvasnievschi  
**Date:** December 2026  
**Status:** Standalone, zero-cross-paper-dependency preprint package (LaTeX/PDF + Python/FLINT/NumPy + portable C+OpenMP [compile-time AVX-512IFMA + bit-identical scalar fallback] + CUDA + Lean 4.36.0 + compact CPU-verifiable witnesses in `results/`).  
*Provenance notice:* Co-developed and verified using Gemini 4 Neon and OpenAI GPT Astra 6.3 under the direction of Mihai Cvasnievschi, and distributed for repositories and venues accepting AI-authored or AI-assisted proofs. For conventional journals with human-only authorship policies, Mihai Cvasnievschi serves as the accountable corresponding human author and this attribution is retained as a full AI-assistance disclosure.

## Main Results (Four-Layer Epistemic Classification)

1. **Miracle Level $\Gamma = \Gamma_{1,1,2}(2) \cap \Gamma_0''(3) \subset \mathrm{SL}_4(\mathbb{Z})$ and Exact Over-$\mathbb{Q}$ / Over-$\mathbb{Z}$ Cohomology (Layers 1 & 2):**
   - Index $[\mathrm{SL}_4(\mathbb{Z}) : \Gamma] = 105 \times 40 = 4{,}200$, quadratic character $\varepsilon(g) = (-1)^{g_{10}}$ descending to the image of $\Gamma_{1,1,2}(2)$ in $\mathrm{PSL}_4(\mathbb{Z})$, and $27$ balanced even left-coset Hecke representatives $\tilde{k}_{a,b,c} \equiv I_4 \pmod 2$ ($\det = 27$) with proved double-coset decomposition, existence, uniqueness, and mod-$2$ character preservation (`Paper17.hecke_decomp_exists_unique`).
   - Pascal Taylor-basis conjugation embeds the norm-$1$ units of every monogenic quartic order $\mathbb{Z}[\alpha]$ possessing an $\mathbb{F}_2$-rational repeated root into $\Gamma_{1,1,2}(2)$ (`Paper17.taylor_basis_embedding`).
   - On Ash's $6$-dimensional well-rounded retract $W_4$ ($[2,2,2,4,4,3,1]$ $\mathrm{SL}_4(\mathbb{Z})$-orbits for $k = 0,\dots,6$, constructed deterministically with unique lexicographic stabilizer canonicalization verified bit-for-bit across `PYTHONHASHSEED=1` and `999999` and worker-history tests), exact over-$\mathbb{Q}$ cycle--cocycle certificates (published as $7\times 7$ rational matrices in `results/paper17_exact_witnesses.json.gz` with a priori row-sum bounds $B_{\mathrm{row}} = 80{,}039{,}424, 26{,}725{,}632$ and exact over-$\mathbb{Z}$ descent checks across all four certificates $\{\mathrm{orig}, \mathrm{v1}\} \times \{1{,}000{,}003, 1{,}000{,}033\}$) prove:
     - $H^2(\Gamma_{1,1,2}(2), \mathbb{Q}; \varepsilon) = 0$ and $\dim H^3(\Gamma_{1,1,2}(2), \mathbb{Q}; \varepsilon) = 2$ (dims $(20, 59, 79, 43)$, ranks $(17, 42, 35)$), resolving all lower-level equivariant rational regularization ambiguity;
     - $\dim H^3(\Gamma, \mathbb{Q}; \varepsilon) = 7$ (surviving dims $2{,}152 / 2{,}584 / 1{,}503$, ranks $1{,}431 / 1{,}146$), exact characteristic polynomial
       $$P_U(X) = X^7 - 61 X^6 + 1077 X^5 - 3393 X^4 - 26541 X^3 + 55161 X^2 + 150903 X - 177147 = (X-1)(X-3)(X+3)^2(X-9)(X-27)^2,$$
     - $\operatorname{rank}_\mathbb{Q}(U_3'' - 27) = 5$, exact trace isomorphism $\operatorname{Tr}_3'' : \ker(U_3'' - 27) \xrightarrow{\sim} \operatorname{im}(\operatorname{Tr}_3'')$ ($\operatorname{rank}((U_3'' - 27)\operatorname{Tr}_3'') = 2$, $\operatorname{rank}[\operatorname{Tr}_3'';\, U_3'' - 27] = 7$), unique slope-$0$ line $\dim(\ker(U_3'' - 1) \cap \ker(\operatorname{Tr}_3'')) = 1$, and unique cochain fixed line ($\operatorname{rank}(A) = 2{,}583$, $\operatorname{rank}(A D_2) = 1{,}431$).
   - Unconditional over-$\mathbb{Z}$ Smith normal form of $D_2$ proves
     $$H^3_{\mathrm{cell}}(W_4/\Gamma, \mathbb{Z}; \varepsilon) \cong \mathbb{Z}^7 \oplus (\mathbb{Z}/2\mathbb{Z})^{17} \oplus (\mathbb{Z}/4\mathbb{Z})^4 \oplus \mathbb{Z}/16\mathbb{Z} \oplus (\mathbb{Z}/3\mathbb{Z})^3$$
     (invariant factors $[2^{17}, 4^2, 12^2, 48]$) and global content $576 = 2^6 \cdot 3^2$ for $[\Psi_{\mathrm{prim}}]$, fixing the cold-build canonical lattice period $\Omega_{\mathrm{true}} = 3^{1} u_\Omega$ with $u_\Omega \equiv 27{,}074{,}740{,}094 \pmod{3^{22}}$ verified across all $1{,}153$ saturated integral $3$-cycles via unimodular FLINT row-HNF.
2. **Conditional $P_3$-Equivariant $4$-Cell Denominator Reduction & Weighted-Filtration $3$-Adic Lifts (Layers 1, 2 & 3):**
   - Eliminates all $1/9$ poles from the $27$-branch $\Gamma_0''(3)$ transfer $\tau_3$ across all 15 bad branch-orbit representatives (covering 22 of $1{,}242$ individual slots, with complete sparse $X$-witnesses exported and independently reconstructed in `--check-spectrum`), lowering $\max v_3(\operatorname{den}\tau_3)$ from $2$ to $1$ (958{,}559 $\to$ 942{,}283 terms, $\operatorname{lcm}\operatorname{den}$ 4{,}608 $\to$ 1{,}536, $v_3 = -2$ entries 85{,}761 $\to 0$) and establishing the input-degree contraction bound $v_3(U_{d,j}) \ge j - 1$ (`Paper17.kTilde_mul_gamma_D3_conj_cols_div3`).
   - Defines the weighted filtration $\operatorname{Fil}^M \mathcal{D} = \{\mu : v_3(\mu_{\mathbf{j}}) \ge M - |\mathbf{j}|\}$ on the continuous $\mathbb{Z}_3$-dual of the integral Tate algebra $\mathbb{Z}_3\langle z_1, z_2, z_3\rangle$, proves $\Delta_3$-stability, and records exact mod-$3^{24}$ GPU lifts at four cutoffs $M \in \{8, 9, 10, 12\}$ ($D = 120, 165, 220, 364$) with measured filtered depths $(6, 6, 9, 12)$ for $\delta^3(3\Phi)$ and $(8, 8, 10, 12)$ for stabilizer equivariance, plus pairwise inter-cutoff retained-moment difference valuations.
   - Publishes the compressed $M = 12$ moment array (`results/Phi_M12_cert.npz`, ~5--6 MiB), enabling CPU-only independent recomputation of deg-$0$ seed specialization, deg-$0$ and higher-degree residuals of $3\Phi - 3 U_3''(\Phi)$, all $1{,}719$ filtered $\delta^3(\Phi)$ defects, and all $4{,}338$ non-identity stabilizer defects via `verify_paper17.py --check-lifts`.
3. **Four Retrospective Benchmark $S_4$ Quartic Orders, Independent Homology Tests, and Exhaustive $4$D Trace-Ellipsoid Certification (Layers 2 & 3):**
   - Certifies unconditionally without floats across `D16448`, `D99584` (index-$4$ ring-class order inside $D_K = 6{,}224$, full $4$-column basis change with $2T^{-1}$ integral), `D80672` ($2 = \mathfrak{p}_1^2 \mathfrak{p}_2^2$, $\mathfrak{p}_2$ proved inert via $Z^2 + Z + 1$), and `D50432` (shifted double root $r \equiv 1 \pmod 2$): Galois $S_4$, Sturm $4/4$ real roots, Round-$2$ maximality, FLINT HNF local dyadic conductors ($\mathfrak{p}_2^2\infty$, $\mathfrak{p}_2^4\infty$, $\mathfrak{p}_1^2\infty$, $\mathfrak{p}_2^2\infty$), pure-integer convex-trace full positive-unit generation on all $5$ orders (including $[\mathcal{O}_{K,+}^\times : \mathbb{Z}[\alpha]_+^\times] = 4$ on `D99584`), and exact Sturm/interval oriented regulator signs $\operatorname{sgn}(R_{\mathrm{or}}) = (-1, +1, -1, +1)$.
   - Normalized by $\Omega_{\mathrm{true}}$ at rigorously bounded precision $K_{\mathrm{out}} = 12$, $M = 12$ torus integrals match $- 8\,\operatorname{sgn}(R_{\mathrm{or}})(1-\sigma)\log_3(u)$ directly at the predicted sign to $B_3 = 9$ ternary digits (93 post-valuation matching trace-free coordinates across the four fields) and pass **three genuinely independent changed homology fillings** (`G1sq` $\det=+2$, `shear12` $\det=+1$, `swapshear12` $\det=-1$, all verified $T' \ne \pm T$) plus **one exact sign-negation control** (`swap12`, $T' = -T$) on `D16448`.
   - At release precision $B_3 = 9$, the zero-float **Exhaustive $4$D Trace-Ellipsoid Recognition Theorem** ($e = 1$, $c^T G_{\mathcal{O}_K} c < 144$ over full maximal orders $\mathcal{O}_K$: $773, 1{,}287, 357, 431$ points) proves unconditionally that *exactly two* irreducible palindromic degree-$8$ polynomial classes modulo $Y \mapsto -Y$ match each supplied vector: precisely $\{P_8(u), P_8(iu)\}$ (sensitivity: $B_3 = 4,\dots,9$ all give $2$ classes; $B_3 = 10$ gives $0$).
4. **Quartic Signature Vanishing-Order and Unit-Rank Dichotomy (Layer 1):**
   - Proves that among quartic signatures $(r_1, r_2)$ with $r_1 + 2 r_2 = 4$, $(4, 0)$ is uniquely characterized by both $r_2 + 1 = 1$ and totally positive unit-torus degree $r_1 + r_2 - 1 = 3$ inside the $6$-dimensional retract $W_4$.
5. **Conjectural Layer (Layer 4):**
   - Analytic convergence as $M \to \infty$ to an infinite overconvergent cocycle, theoretical derivation of the multiplier $8$ and orientation sign $-\operatorname{sgn}(R_{\mathrm{or}})$, prospective testing on withheld fields, full $(S, T)$-smoothed Gross--Stark datum identification, and comparison with the torus-bundle Eisenstein class of Roset--Xu (`arXiv:2512.11514`, `arXiv:2612.00415`) remain open conjectures.

## Directory Layout

- `sl4_overconvergent_quartic_class_fields.tex` / `.pdf` — Complete standalone preprint manuscript.
- `verify_paper17.py` — Standalone zero-float multi-mode verifier (`--check`, `--exact-only`, `--write-results`, `--check-geometry`, `--check-spectrum`, `--check-saturation`, `--check-lifts`, `--check-integrals`, `--check-all`, `--cache-dir`, `--all-tori`, `--use-repo-pylibs`).
- `requirements.txt` & `requirements-lock.txt` — Portable minimum requirements and exact tested environment lock.
- `results/paper17_summary.json` — Provenance-tagged zero-float canonical summary JSON (`paper17.v3`, no wall-clock timings).
- `results/paper17_exact_witnesses.json.gz` — Zero-float, timing-free exact witness archive (`paper17.witnesses.v3`: 18-file SHA-256 manifest, $7\times 7$ rational matrices `U_H_Q` & `T_H_Q`, a priori row-sum bounds, pole-reduction sparse witness summary, $M \in \{8, 9, 10, 12\}$ lift defects, filtered depths, pairwise inter-cutoff differences, and 8-torus evaluations at bounded `K_out`).
- `results/Phi_M12_cert.npz` — Compressed $M = 12$ moment array ($2{,}726 \times 364$ mod $3^{24}$, `allow_pickle=False`, ~5--6 MiB) for CPU-side independent verification of deg-$0$ specialization, residuals, $\delta^3$, and stabilizer defects.
- `src/` — Complete portable Linux C+OpenMP (compile-time AVX-512IFMA or `-mno-avx512ifma` scalar fallback), CUDA, and Python pipeline (zero hardcoded developer paths; configurable via `SL4_CACHE_DIR` / `SL4_LIB_DIR`; atomic `.tmp` writes; separate non-hashed `.timing.json` run logs).
- `lean/` — Standalone Lean 4.36.0 package (`paper17` / `Paper17`, $5$ modules, $76$ explicit named theorems with $100\%$ typed signature-stability coverage, $29/29$ pinned public definitions, $197$ namespace theorems, $261$ imported declarations, strict `scripts/Audit.lean` with error-log guard and axioms strictly in `[propext, Classical.choice, Quot.sound]`).

## Hardware, OS, and Toolchain Requirements

- **Standalone verification (`--check` / `--exact-only`) & Lean audit:** Linux/macOS/WSL, Python `3.10.12`, `python-flint==0.9.0` (FLINT `3.6.0`), `numpy==1.21.5`, `< 1 GB` RAM, `~2 s` runtime (zero GPU required).
- **CPU-side deep cache & lift/defect replay (`--check-all --all-tori`):** Linux, GCC `11.4.0` (`-O3 -fopenmp -shared -fPIC`; compile-time AVX-512IFMA with `-march=native` or portable bit-identical scalar C with `-mno-avx512ifma`), `~4 GB` RAM, `~15--20 min` runtime (zero GPU required).
- **Full from-scratch cold rebuild + GPU lifts ($M \in \{8,9,10,12\}$):** Linux with `fork` multiprocessing (`~16` CPU cores, `~32 GB` RAM, `~10 GB` temporary disk for `lu_dL2` cache) and an NVIDIA GPU with $\ge 16$ GB VRAM (tested on RTX 4090, CUDA `nvcc -O3 -arch=sm_89`).

## Clean Standalone Reproduction

```bash
# 1. Install Python dependencies (use requirements-lock.txt for exact tested versions)
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements-lock.txt

# 2. Fast standalone zero-float verification (~2s, no binary caches or GPU required)
python3 -B verify_paper17.py --check
# (Use --exact-only to skip the optional LLL heuristic diagnostic; in the parent workspace without a venv, pass --use-repo-pylibs.)

# 3. Lean 4.36.0 build and strict 76/76 theorem + 29/29 public-definition & axiom audit
(cd lean && lake build && lake env lean scripts/Audit.lean)

# 4. Compile portable CPU C library (compile-time AVX-512IFMA or portable scalar fallback) and CUDA library
gcc -O3 -march=native -fopenmp -shared -fPIC -o src/libsl4_fast_mod3k.so src/sl4_fast_mod3k.c
# (For non-AVX-512 CPUs, omit -march=native or add -mno-avx512ifma; verified bit-for-bit identical.)
nvcc -O3 -arch=sm_89 --shared -Xcompiler -fPIC -o src/libsl4_cuda_mod3k.so src/sl4_cuda_mod3k.cu

# 5. Complete from-scratch cold rebuild (worker-history-independent, two-seed-verified)
mkdir -p .cache
export SL4_CACHE_DIR="$PWD/.cache"
export SL4_LIB_DIR="$PWD/src"
export PYTHONHASHSEED=1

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

# Target-independent lattice period and over-Z SNF saturation
python3 src/sl4_primitive_period.py
python3 src/sl4_exact_saturation.py

# GPU LU (d_L=1 diagnostic metadata + d_L=2 lifts across M=8, 9, 10, 12; separate .timing.json logs)
SL4_NO_SAVE_LU=1 python3 src/sl4_gpu_lift_v1.py --dL 1 --lu-only
python3 src/sl4_gpu_lift_v1.py --dL 2 8 9 10 12

# Cold 8-torus construction (4 fields + 3 independent homology fillings + 1 sign control) & multi-cutoff evals
python3 src/sl4_build_p3_tori.py
for M in 8 9 10 12; do python3 src/sl4_p3_112_eval.py "$M"; done
python3 src/sl4_zero_cal_blind_synth.py 12 9
python3 src/sl4_export_witnesses.py

# 6. Full CPU cache + LIVE M=12 lift/defect + 1,153-cycle HNF + 8-torus audit
python3 -B verify_paper17.py --check --check-all --cache-dir "$SL4_CACHE_DIR" --all-tori

# 7. Compile PDF (three passes, 0 warnings, 0 overfull/underfull boxes)
pdflatex -interaction=nonstopmode sl4_overconvergent_quartic_class_fields.tex
pdflatex -interaction=nonstopmode sl4_overconvergent_quartic_class_fields.tex
pdflatex -interaction=nonstopmode sl4_overconvergent_quartic_class_fields.tex
```
