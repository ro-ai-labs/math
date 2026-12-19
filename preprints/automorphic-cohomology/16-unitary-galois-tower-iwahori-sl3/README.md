# A Full Special Unitary Galois Tower Ramified at One Finite Prime via the Iwahori Cohomology of $\mathrm{SL}_3(\mathbb{Z})$

**Authors:** Gemini 4 Neon and OpenAI GPT Astra 6.3, directed by Mihai Cvasnievschi  
**Date:** December 2026  
**Status:** Standalone, zero-cross-paper-dependency preprint package (LaTeX/PDF + Python/FLINT/NumPy + Lean 4.36.0).  
*Provenance notice:* Co-developed and verified using Gemini 4 Neon and OpenAI GPT Astra 6.3 under the direction of Mihai Cvasnievschi, and distributed for repositories and venues accepting AI-authored or AI-assisted proofs. For conventional journals with human-only authorship policies, Mihai Cvasnievschi serves as the accountable corresponding human author and this attribution is retained as a full AI-assistance disclosure.

## Companion on the split levels

[Elementary generation and integral Hecke planes](companions/split_generation.pdf) · [LaTeX source](companions/split_generation.tex)

The companion gives a proof of the subgroup assertion without maximal-subgroup tables. It applies at 19 and 43 and more generally when $p\equiv1\bmod3$ and $(p^2+p+1)/3$ is prime. It also distinguishes primitivity of individual eigenvectors from saturation of their span. The proof of the finite group theorem is independent of the Galois representation construction.

The optional second check reproduces the Smith factors and all fourteen Hecke actions on the saturated pairs. It requires NumPy and python-flint 0.9.0, with assertions enabled. The [split-level routines](src/verify_sl3_towers_19_43.py) are from Gemini Neon’s revision `5917fea`.

```bash
python3 -IBO companions/verify_split_generation.py
python3 -IB companions/verify_split_pairs.py src
```

## Main Results (with Explicit Epistemic Status)

1. **Full Special Unitary $127$-Adic Galois Tower Ramified Only at $127$ (Theorem 1.1 — Mathematical theorem + Certified computation + Lean-verified algebraic & finite-field cores):** For $p = 127$, $L/\mathbb{Q}_p$ unramified quadratic, and $\mathcal{U}$ the special unitary group scheme over $\mathbb{Z}_p$ of a unimodular rank-$3$ Hermitian $\mathcal{O}_L$-lattice, there exists a continuous surjection $r : \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \twoheadrightarrow \mathcal{U}(\mathbb{Z}_{127})$ unramified at every finite prime $t \ne 127$. Every finite quotient $\mathcal{U}(\mathbb{Z}/127^m\mathbb{Z})$ ($m \ge 1$) occurs in a compatible Galois tower over $\mathbb{Q}$ ramified only at $127$, with base layer $\mathrm{SU}_3(127) \simeq \mathrm{PSU}_3(127)$. Resolves Porat's open level-$127$ Hecke computation (`arXiv:2609.01776`, $\dim H^3(I_{127}, \mathbb{Q}) = 73$) via a multiplicity-$1$ non-essentially-self-dual untwisted Steinberg cuspidal pair over $D = \mathbb{Q}(\sqrt{-15})$ ($a_2 = 3$, $a_3 = (1 \pm \sqrt{-15})/2$, $a_5 = -3 a_3$, opposite conjugates $b_t = \overline{a}_t$, length-$0$ normalizer $\omega = +1$, exact rational Ramanujan discriminants $-\frac{135}{16}, -\frac{1391}{81}, -\frac{5319}{625} < 0$). Also satisfies all local ordinarity and residual hypotheses of Barrera Salazar–Graham–Williams (`arXiv:2508.10225`, Theorem 9.2.6) at $p = 127$ (Corollary 1.2).
2. **Elementary Self-Contained $p$-Adic Lifting Criterion for $\mathcal{U}(\mathbb{Z}_p)$, $p \ge 5$ (Theorem 1.3 — Mathematical theorem; algebraic lemmas and abstract congruence-filtration argument verified in Lean 4.36.0):** Proves from scratch (without invoking general group-scheme lifting machinery as a black box) that any closed subgroup $H \le \mathcal{U}(\mathbb{Z}_p)$ surjecting onto $\mathrm{SU}_3(\mathbb{F}_p)$ for prime $p \ge 5$ equals $\mathcal{U}(\mathbb{Z}_p)$, via the universal nilpotent powering congruence $(1 + a + pb)^p \equiv 1 + pa \pmod{p^2}$ ($a^2 = 0$, $p \ge 5$), an explicit $8$-element $\mathrm{SU}_3(\mathbb{F}_p)$-conjugate basis of $\mathfrak{su}_3(\mathbb{F}_p)$ with universal $8 \times 8$ determinant $-\frac{3}{4} d^3$, and Hensel $p$-th powering.
3. **Global Steinberg Dual Survival vs. Split-Prime Torus Contraction Obstruction (Theorem 1.4 — Mathematical theorem + Certified computation + Lean-verified algebraic cores):** For $\Gamma = \Gamma_0'(q; \mathbb{Z}[1/\ell])$ ($q \equiv 3 \pmod 4$, $\ell \in \{5, 7, 13\}$, odd Legendre character $\eta$), proves $H^2(\Gamma, W(\eta)) = 0$, $H^2(\Gamma, W^*(\eta)) \simeq \operatorname{Hom}_{\mathrm{SL}_3(\mathbb{Q}_\ell)}(W, \mathcal{H}^2)$, and exact Steinberg-dual dimensions $5, 11, 5, 11$ at $(q,\ell) \in \{(11,13), (43,7), (23,5), (43,5)\}$ (plus cuspidal Steinberg multiplicity $9$ at $(31,7)$ where $\eta(7) = +1$, along with non-essentially-self-dual classes at $(23,5)$, $(31,7)$, and quartic $(43,5)$), while proving a general split-prime torus contraction obstruction killing top-degree cohomology $H^r(T, \mathcal{M}(\eta)) = 0$ for smooth duals $W^*$, bounded measures $\mathcal{D}^0_0$, and locally analytic mass-zero distributions $\mathcal{D}^{\mathrm{la}}_0$ on $\mathbb{P}^2(\mathbb{Q}_\ell)$ and $\check{\mathbb{P}}^2(\mathbb{Q}_\ell)$.

## Directory Layout

- `unitary_galois_tower_iwahori_sl3.tex` / `.pdf` — Complete standalone preprint manuscript (including the formalization-scope table in Section 6).
- `requirements.txt` — Python dependencies: pinned `python-flint==0.9.0`, supported range `numpy>=1.21.5` (tested on `numpy==1.21.5` and `numpy==2.2.6`).
- `src/` — Standalone Python verification suite:
  - `modular_symbols_sl3.py` — Exact modular-symbol $H^3$ ranks, $\mathbb{Z}$-verified Hecke actions ($T_{2,1}, T_{3,1}, T_{2,1}+T_{3,1}$), exact rational joint-kernel restrictions (including scalar-matrix checks), and a direct $\Delta_{11}'$-representative check at $(11, 13)$ (reusing the symbol-space construction and `subdivide_balanced` while bypassing the transformed Hecke formula).
  - `verify_eigenpair127.py` — Independent full-flag certificate verifier sharing no code with `modular_symbols_sl3.py` (pure NumPy for signed-permutation, Manin, $T_{2,1}, T_{2,2}, T_{3,1}, T_{5,1}$ across all $2{,}080{,}896$ flags; FLINT LLL for balanced unimodular subdivision with $\det > 7$ in $T_{3,2}, T_{5,2}$ and $\omega = +1$; tamper regression check).
  - `verify_galois_and_lift.py` — Exact FLINT checks for residual irreducibility, genericity, Frobenius orders ($128, 16003, 16128$), exact rational Ramanujan discriminants, maximal-subgroup exclusion, exact $\mathbb{Q}[d]$ polynomial interpolation for the $-\frac{3}{4}d^3$ Lie-span determinant, mixed-level $(31,7)/(43,5)$ tests (including exact $\operatorname{ord}_{31}(7) = 15$), and $21$-digit $\mathrm{SL}_3(\mathbb{Q}_\ell)$ analytic-splitting consistency diagnostics across all $7$ regimes at $\ell = 5, 7, 13$.
  - `verify_paper16.py` — Master runner (`--fast`, `--full`, mutually exclusive `--check` / `--write-results`, `--use-repo-pylibs`; passing `--check` or `--write-results` implies `--full` and is incompatible with `--fast`, certifying byte-identical gzip regeneration of `pair127.tsv.gz` plus raw UTF-8 byte equality against `paper16_summary.json`).
- `results/` — Compressed level-$127$ integral eigenpair certificate `pair127.tsv.gz` (SHA-256 `d6b0669e85b7db2d95ca91ad72b5c7032d5cec1126b8af15df02e50e6457110b`) and zero-float canonical summary `paper16_summary.json` (`paper16.v2`).
- `lean/` — Standalone Lean 4.36.0 package (`paper16` / `Paper16`, 4 modules, 48 explicit named theorems, 169 namespace theorem declarations, 293 imported declarations, strict `scripts/Audit.lean` with 33 distinct typed signature-stability guards, universal canonical-ring/Frobenius-automorphism laws, and exact-determinant regression checks). Source releases should be packaged from the tracked source files (excluding `lean/.lake/`, listed in `lean/.gitignore`) so standalone builds fetch the pinned dependencies cleanly from `lean/lake-manifest.json`; CI should verify the process exit code of `lake env lean scripts/Audit.lean`.

## Tested Reference Toolchain

- Python `3.10.12`
- `python-flint==0.9.0` (FLINT `3.6.0`), `numpy==1.21.5` (also independently verified on `numpy==2.2.6`)
- Lean `4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Clean Standalone Reproduction

```bash
# 1. Install Python dependencies in a clean virtualenv (or virtualenv .venv)
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt

# 2. Fast verification (~38s: all 2,080,896 flags for T_{2,1}, T_{2,2}, T_{3,1}, T_{3,2},
#    5,000 flags for T_{5,1}, T_{5,2}, omega = +1, all Galois/lift/splitting checks,
#    direct mixed-level Hecke check, levels 19 & 43, and fast mixed levels)
python3 -B src/verify_paper16.py --fast

# 3. Full verification + certificate regeneration + raw UTF-8 byte-equality check (~5 min:
#    all 2,080,896 flags including T_{5,1}, T_{5,2}, byte-identical pair127.tsv.gz
#    regeneration, two-prime level-127 H^3=73, and all 5 mixed levels)
python3 -B src/verify_paper16.py --full --check
# (In the parent workspace without a venv, pass --use-repo-pylibs or set PAPER16_USE_REPO_PYLIBS=1.)

# 4. Lean 4.36.0 build and strict axiom/signature audit
#    (In a standalone source copy without lean/.lake/, lake fetches pinned Mathlib automatically.)
(cd lean && lake build && lake env lean scripts/Audit.lean)

# 5. Compile PDF (three passes, 0 warnings, 0 overfull/underfull boxes)
pdflatex -interaction=nonstopmode unitary_galois_tower_iwahori_sl3.tex
pdflatex -interaction=nonstopmode unitary_galois_tower_iwahori_sl3.tex
pdflatex -interaction=nonstopmode unitary_galois_tower_iwahori_sl3.tex
```
