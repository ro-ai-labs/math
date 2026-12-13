# Release History

- **`v4.3.0` (2026-12-13) — Paper 06 (Universal Infinitesimal-Flag Elliptic $\mathrm{SL}_3(\mathcal{O}_K)$ $2$-Cocycles, Complex 2D Projective Shintani Telescoping & Degree-6 $L$-Values):**
  - Added isolated Paper 06 folder (`preprints/06-higher-rank-elliptic-sczech-cocycles/`): pure journal-grade manuscript (`higher_rank_elliptic_sczech_cocycles.tex`), publication vector Figure 8 (`fig8_higher_rank_sl3_shintani.pdf`), and isolated Lean 4.36.0 Lake package (`paper06`, importing `paper05`, `17` public / `29` kernel declarations in `Paper6/HigherRankSczech.lean`, zero `sorry`s, standard axioms only, kernel-audited via `scripts/Audit.lean`).
  - Added self-contained Python engine `python/src/ecdlp_barriers/higher_rank_sczech.py` (standard library + `mpmath` only), SHA-256-certified audit `higher_rank_sczech_audit.json`, figure generator `generate_paper6_figure.py`, and automated test suite `test_higher_rank_sczech.py` (`4/4` passing, bringing the suite to `37` tests and `43` certified datasets).
  - Updated `README.md`, `CONTENTS.md`, `formalization.yaml`, `CITATION.cff`, `python/reproduce.sh`, and `.github/workflows/ci.yml` to cover all seven isolated packages (`paper00` through `paper06`, `3,823` kernel declarations across `126` zero-`sorry` modules).

- **`v4.2.0` (2026-12-13) — Journal-Focused Split of Paper 02 & Three Buildable Companion Manuscripts (Zero Deletion):**
  - Refactored `preprints/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.tex` into a crisp pure number-theory manuscript (Sections 1–5 + Lean Appendix A, ~155-word abstract) centered strictly on zero-constant holomorphic reciprocity, the Eisenstein symbol $\mathcal{J}_{-3}$ (integrality, involution, quasi-periodicity, $O(\log N(c))$ Euclidean descent, global extremality with unique exceptional norm $19$, and mod-$p$ unique lifting), and the $X_0(N)$ modular rigidity dichotomy with $N \ge 7$ residue jumps.
  - Removed all cryptographic/ECDLP framing, marketing wording, and inline Lean lemma names from the main manuscript, consolidated corroborating censuses into a dedicated Computational Verification section, moved the `22` supporting Lean lemmas into Appendix A, and added canonical references (Katz 1976, Weil 1976, Sczech 1993, Ito 1987b).
  - Extracted every moved section without deletion into three standalone buildable companion manuscripts under `preprints/02-holomorphic-elliptic-reciprocity/companions/`: `fourier_asymptotics_and_variance.tex` (pure analytic number theory with proof-expansion roadmap), `bianchi_cocycles_and_link_abelianization.tex` (with honest Ghys reframing plus Harder 1987, Sczech 1993, Ito 1987b, Duke–Imamoğlu–Tóth 2017), and `secp256k1_oracle_and_deformation_notes.tex` (generic median-of-means phase unwrapping, 256-bit `secp256k1` forward benchmarks, Picard–Fuchs jet closure, and the open evaluator frontier), while preserving the original `v3.0.2` omnibus `.tex`/`.pdf` in `archive/`.

- **`v4.1.0` (2026-12-13) — Isolated Per-Paper Lean 4 Packages & Cross-Paper Lake Dependencies:**
  - Split the monolithic top-level `lean/` project into six isolated Lean `v4.36.0` Lake packages colocated inside each paper folder (`preprints/00-…/lean/` through `preprints/05-…/lean/`), linked via native Lake local path dependencies (`paper00 → paper01 → paper02 → paper03 → paper04 → paper05`) and sharing a single `.lake/packages` Mathlib cache via `packagesDir = "../../../.lake/packages"`.
  - Fixed and integrated `Paper1/ScalarInferenceGap.lean` (`12` public theorems cross-importing `TraceCriterion.RelationSoundness` from Paper 00), exposed `m2mul`/`m2inv`/`m2comm` from Paper 02 for direct reuse by Paper 03, and relocated Paper 05's Palomar / Comparator challenge suite (`ComparatorChallenges/Paper5.{lean,json}`, `Paper5/Solution.lean`, `scripts/verify_comparator_spec.py`) into `preprints/05-…/lean/`.
  - Audited all six isolated Lean packages end-to-end (`3,794` kernel theorem declarations across `125` zero-`sorry` proof modules; standard axioms `[propext, Classical.choice, Quot.sound]` only) and updated GitHub Actions CI, `formalization.yaml`, `README.md`, `CONTENTS.md`, and all six per-paper READMEs.

- **`v4.0.0` (2026-12-13) — Repository Restructuring & Unified Verification Architecture:**
  - Tagged the pre-restructuring repository snapshot (commit `4b30272`) permanently as `v3.3.0-archive`.
  - Adopted a clean top-level layout (`preprints/`, `lean/`, `python/`, `formalization.yaml`, `CONTENTS.md`, `HISTORY.md`, `CITATION.cff`, `.github/workflows/ci.yml`).
  - Promoted all six manuscripts (Papers 0–5) into dedicated `preprints/00-…` through `preprints/05-…` directories with per-paper BibTeX and verification READMEs.
  - Eliminated Lean duplication by unifying Paper 0 (`116` modules, `3,473` kernel theorem decls) and Papers 1–5 (`126` public theorems across `ClassicalBarrierClosures.lean` and `Paper5Solution.lean`) into a single `lean/` Lake project with Palomar / `comparator`-compatible `lean/ComparatorChallenges/Paper5.{lean,json}` and automated kernel axiom audits (`AuditPaper0.lean`, `AuditPapers1To5.lean`).
  - Consolidated the Python verification package (`python/`, `42` SHA-256-certified datasets, `33/33` pytest tests, all `7` vector figure generators).

- **`v3.3.0` (2026-12-12) — Paper 5 (Torsion Bianchi Cohomology, Scholze Eigenclasses, Orthogonal Root-Number Selection & Palomar Lean 4):**
  - 100% Sczech cup surjection onto mod-$q$ torsion cohomology across $D \in \{-3, -4, -7\}$, including unliftable absolutely irreducible Scholze eigenclasses on acuspidal $\mathbb{Z}[i]$ levels $5+2i$ ($q = 3$) and $6+i$ ($q = 5$, $5 \nmid 37 \pm 1$).
  - Universal Multiplicity-Free Orthogonal Root-Number Vanishing ($\operatorname{Hom}_G(\bigwedge^2 V, \mathbf{1}) = 0$), odd-prime Lutz Mordell–Weil rank $\ge 1$ certificates, and 12-curve $K_1$-Bessel central $L$-value dichotomy (Figure 7).
  - Palomar-style Mathlib-only Lean 4 formalization (`10` headline theorems + Wave 14).

- **`v3.2.0` (2026-12-12) — Paper 4 (Cuspidal Bianchi Cohomology $H^2_{\mathrm{cusp}}$, Direct Bar-Resolution Hecke & Borromean Massey Basis):**
  - Orbit-averaged Sczech transfer collapse, Rotation-Dilation Boundary Rank Dichotomy, $L^* = +1$ parity selection, cuspidal $H^2$ generation on `10/11` manifolds, `24/24` non-base-change elliptic-curve traces via direct $2$-cocycle Hecke operators, unimodular Borromean triple Massey basis (Figure 6, Wave 13).

- **`v3.1.0` (2026-12-12) — Paper 3 (Universal $G_2^*$ Sczech Cocycles, $D = -7$ Reciprocity & All Four Arithmetic Two-Bridge Links):**
  - Arbitrary-curve $G_2^*$-corrected Sczech $1$-cocycle, pure-integer $\mathcal{K}_{-7} \in \mathcal{O}_{-7}$, complete $O(\log\|\gamma\|)$ linking formulas for $4_1, 5_1^2, 6_2^2, 6_3^2$ (Figure 5, Wave 12).

- **`v3.0.0` – `v3.0.2` (2026-12-12) — Paper 1 & Paper 2 Frozen Submission Candidates:**
  - Repaired scalar Sczech exceptional-row cocycle, strengthened admissible-column hypotheses, two-term Whitehead linking formulas, exact cohomology rank witnesses (`20/20`, `9/12` odd / `12/12` full), $O(\ln^2 n)$ mixed weight-$2$ variance bound, and clean 3-pass `pdfLaTeX` builds (Figures 1–4, 88 Lean lemmas).

- **`v2.0.0` – `v2.4.2` (2026-12-12) — Holomorphic Elliptic-Unit Reciprocity & Modular Rigidity:**
  - Separated Paper 1 and Paper 2, proved unconditional $\mathbb{Z}[\omega]$-integrality, duplication-conjugation involution, $19/25$ $O(\log N(c))$ Euclidean algorithm, unconditional global extremality (unique exceptional norm $19$), Chowla–Selberg Fourier asymptotics, and $N \ge 7$ residue-jump expansion.

- **`v1.0.0` – `v1.2.0` (2026-12-05 – 2026-12-12) — Paper 0 & Initial ECDLP Barriers Package:**
  - Formalized Paper 0 (*Counting mixed conic sections on elliptic curves and traces in a genus-two family*) across 116 Lean 4 modules with certified Python genus-two trace censuses, followed by the initial standalone `ecdlp-barriers` package.
