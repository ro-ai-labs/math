# Manuscript Catalogue (`CONTENTS.md`)

**7 isolated per-paper directories · 8 publication figures · 7 cross-linked Lean 4.36.0 Lake packages (`126` zero-`sorry` proof modules, `3,823` kernel theorem declarations) · 43 SHA-256-certified datasets · 37 automated tests.**

---

## 00. Counting mixed conic sections on elliptic curves and traces in a genus-two family

- **Directory:** [`preprints/00-mixed-conic-sections-genus-two/`](preprints/00-mixed-conic-sections-genus-two/README.md)
- **Files:** [PDF](preprints/00-mixed-conic-sections-genus-two/paper.pdf) · [LaTeX](preprints/00-mixed-conic-sections-genus-two/paper.tex) · [Proof index](preprints/00-mixed-conic-sections-genus-two/FORMAL_PROOFS.txt) · [Prior-art audit](preprints/00-mixed-conic-sections-genus-two/prior_art_audit.txt) · [Interactive visual explainer](preprints/00-mixed-conic-sections-genus-two/visual_explainer/index.html)
- **Lean 4 (isolated package `paper00`):** [`lean/TraceCriterion.lean`](preprints/00-mixed-conic-sections-genus-two/lean/TraceCriterion.lean) (`118` modules, `3,480` kernel theorem declarations, audited by [`lean/scripts/Audit.lean`](preprints/00-mixed-conic-sections-genus-two/lean/scripts/Audit.lean); depends only on `mathlib`)
- **Python verification:** [`python/paper0_conic_sections/sextic_zeta_reconstruction.py`](python/paper0_conic_sections/sextic_zeta_reconstruction.py) (`7,398` models, `14,796` direct point counts)

**Summary:** Characterizes when six points with rational abscissae on an elliptic curve form a reducible conic, counts these configurations over finite fields, relates their distribution on `secp256k1` to point counts and all-degree zeta series on a family of genus-two curves, and proves that four geometrically distinct genus-two curves have identical point counts over every finite extension of the `secp256k1` base field.

---

## 01. Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms

- **Directory:** [`preprints/01-secp256k1-classical-barriers/`](preprints/01-secp256k1-classical-barriers/README.md)
- **Files:** [PDF](preprints/01-secp256k1-classical-barriers/secp256k1_classical_barriers.pdf) · [LaTeX](preprints/01-secp256k1-classical-barriers/secp256k1_classical_barriers.tex)
- **Lean 4 (isolated package `paper01`, requires `paper00`):** [`lean/Paper1/ClassicalBarriers.lean`](preprints/01-secp256k1-classical-barriers/lean/Paper1/ClassicalBarriers.lean) (`48` public theorems) + [`lean/Paper1/ScalarInferenceGap.lean`](preprints/01-secp256k1-classical-barriers/lean/Paper1/ScalarInferenceGap.lean) (`12` public theorems importing `TraceCriterion.RelationSoundness` from Paper 00; `144` kernel declarations total, audited by [`lean/scripts/Audit.lean`](preprints/01-secp256k1-classical-barriers/lean/scripts/Audit.lean))
- **Python verification:** [`python/src/ecdlp_barriers/barriers.py`](python/src/ecdlp_barriers/barriers.py), [`blueprint_closures.py`](python/src/ecdlp_barriers/blueprint_closures.py), [`cross_trace.py`](python/src/ecdlp_barriers/cross_trace.py), [`sublinear_eval.py`](python/src/ecdlp_barriers/sublinear_eval.py)

**Summary:** Systematizes structural barriers for selected classical ECDLP approaches across Closures A–H (étale/connected obstruction, target-order law, isogeny/cover constraints, Solinas & symmetrized-Semaev Coppersmith invariance, conditional Mazur torsion obstruction, Kummer fiber equivariance, projective adjunction rigidity, $r \le 3$ AM–GM bound, 2-isogeny $\mathrm{SU}(2)$ collapse, Mellin thermalization) and Programs I–III (Picard–Fuchs jet closure & restricted $\widetilde{O}(n^{2/3})$ Cauchy displacement trade-off; faithful finite-dimensional elliptic monoid bound $\dim_{\mathbb{F}_p}(A) \ge \operatorname{ord}_n(p)$, multi-twist Galois orthogonality, Néron–Tate/Somos-4 growth, $X_0(27)$ Tate shattering; $S_3/S_4$ grading, F4 separation, amortized $r$-SUM threshold, Parseval bounds, and Wagner $k$-tree obstructions). Explicitly scoped to stated models without claiming exhaustiveness.

---

## 02. Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity

- **Directory:** [`preprints/02-holomorphic-elliptic-reciprocity/`](preprints/02-holomorphic-elliptic-reciprocity/README.md)
- **Main Manuscript (journal-focused core):** [LaTeX](preprints/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.tex) · Figures 1–2 in [`figures/`](preprints/02-holomorphic-elliptic-reciprocity/figures/)
- **Buildable Companions (extracted without deletion):** [Fourier Asymptotics & $L^4$ Moments](preprints/02-holomorphic-elliptic-reciprocity/companions/fourier_asymptotics_and_variance.tex) (Fig 3) · [Bianchi Cocycles & Link Abelianization](preprints/02-holomorphic-elliptic-reciprocity/companions/bianchi_cocycles_and_link_abelianization.tex) (Fig 4) · [Cryptographic Interface & `secp256k1` Notes](preprints/02-holomorphic-elliptic-reciprocity/companions/secp256k1_oracle_and_deformation_notes.tex) · [Archived `v3.0.2` Omnibus PDF](preprints/02-holomorphic-elliptic-reciprocity/archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf)
- **Lean 4 (isolated package `paper02`, requires `paper01`):** [`lean/Paper2/HolomorphicReciprocity.lean`](preprints/02-holomorphic-elliptic-reciprocity/lean/Paper2/HolomorphicReciprocity.lean) (`40` public theorems / `118` kernel declarations: `22` main paper + `10` Fourier companion + `8` Bianchi companion, exporting `m2mul`, `m2inv`, `m2comm` to Paper 03; audited by [`lean/scripts/Audit.lean`](preprints/02-holomorphic-elliptic-reciprocity/lean/scripts/Audit.lean))
- **Python verification:** [`reciprocity.py`](python/src/ecdlp_barriers/reciprocity.py), [`bianchi_knots.py`](python/src/ecdlp_barriers/bianchi_knots.py), [`audit_bianchi_homomorphisms_and_knots.py`](python/scripts/audit_bianchi_homomorphisms_and_knots.py), [`audit_euclidean_extremality_and_shortcuts.py`](python/scripts/audit_euclidean_extremality_and_shortcuts.py)

**Summary:** Main manuscript focuses strictly on the pure number-theory core: the weight-$0$ meromorphic translate-defect symbol $\mathcal{D}_{E,U}(a, c)$ obeying zero-constant reciprocity ($\mathcal{D}/c + \mathcal{D}/a = 0$); for $\mathcal{J}_{-3}(a,c) \in \mathbb{Z}[\omega]$, proves $\mathbb{Z}[\omega]$-integrality, a closed form at $a = 2$, duplication-conjugation involution via finite Fourier self-duality, even and diagonal quasi-periodicity, an $O(\log N(c))$ Euclidean algorithm ($19/25$ hexagonal Voronoi contraction), global extremality with unique exceptional norm $N(c) = 19$, and single-residue mod-$p$ unique lifting ($p \ge 11$); and classifies $X_0(N)$ modular rigidity across all $N \ge 3$ with an exact three-term residue-jump expansion for $N \ge 7$ (resonances at $N = 7, 8$). The Chowla–Selberg Fourier/$L^4$ theory, Bianchi Eisenstein cocycles and link abelianization formulas, and `secp256k1` oracle/deformation interface notes are preserved as three standalone buildable companions.

---

## 03. Universal Elliptic Sczech $1$-Cocycles, Pure-Integer $D = -7$ Reciprocity, and Complete $O(\log\|\gamma\|)$ Linking Formulas for All Arithmetic Two-Bridge Links

- **Directory:** [`preprints/03-universal-bianchi-sczech-cocycles/`](preprints/03-universal-bianchi-sczech-cocycles/README.md)
- **Files:** [PDF](preprints/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.pdf) · [LaTeX](preprints/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.tex) · [Figure 5](preprints/03-universal-bianchi-sczech-cocycles/figures/fig5_universal_two_bridge_links.pdf)
- **Lean 4 (isolated package `paper03`, requires `paper02`):** [`lean/Paper3/UniversalSczech.lean`](preprints/03-universal-bianchi-sczech-cocycles/lean/Paper3/UniversalSczech.lean) (`10` public / `10` kernel theorem declarations, directly importing `Paper2.HolomorphicReciprocity` and reusing `m2mul`, `m2inv`, `m2comm`; audited by [`lean/scripts/Audit.lean`](preprints/03-universal-bianchi-sczech-cocycles/lean/scripts/Audit.lean))
- **Python verification:** [`universal_sczech.py`](python/src/ecdlp_barriers/universal_sczech.py), [`audit_universal_sczech_and_two_bridge.py`](python/scripts/audit_universal_sczech_and_two_bridge.py)

**Summary:** Proves $\int_E F_2\,dA = 0$ on every complex elliptic curve via a doubling argument and constructs the exact $G_2^*(\Lambda)$-corrected scalar Sczech $1$-cocycle globally on $\mathrm{SL}_2(\mathrm{End}(E))$ across arbitrary class numbers $h_K \ge 1$ and non-CM curves (`384/384` 42-digit checks). Establishes pure-algebraic $D = -7$ reciprocity $\mathcal{K}_{-7} \in \mathcal{O}_{-7}$ ($G_{2,\mathrm{alg}}^* = +1$, $4/7$ Voronoi bound, `1,424` Schreier checks, `18/18` pure-Eisenstein cusp rank), completes $O(\log\|\gamma\|)$ linking formulas for all four arithmetic two-bridge hyperbolic links ($4_1, 5_1^2, 6_2^2, 6_3^2$), and proves universal Gaussian unipotent quasi-periodicity and imaginary-branch integrality.

---

## 04. Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi Cohomology and Direct Bar-Resolution Hecke Extraction

- **Directory:** [`preprints/04-bianchi-sczech-cup-products-cuspidal/`](preprints/04-bianchi-sczech-cup-products-cuspidal/README.md)
- **Files:** [LaTeX](preprints/04-bianchi-sczech-cup-products-cuspidal/bianchi_sczech_cup_products_cuspidal.tex) · [Figure 6](preprints/04-bianchi-sczech-cup-products-cuspidal/figures/fig6_bianchi_sczech_cup_products.pdf)
- **Lean 4 (isolated package `paper04`, requires `paper03`):** [`lean/Paper4/BianchiCupProducts.lean`](preprints/04-bianchi-sczech-cup-products-cuspidal/lean/Paper4/BianchiCupProducts.lean) (`12` public theorems / `16` kernel declarations, importing `Paper3.UniversalSczech`; audited by [`lean/scripts/Audit.lean`](preprints/04-bianchi-sczech-cup-products-cuspidal/lean/scripts/Audit.lean))
- **Python verification:** [`bianchi_cup_products.py`](python/src/ecdlp_barriers/bianchi_cup_products.py), [`audit_bianchi_cup_products.py`](python/scripts/audit_bianchi_cup_products.py)

**Summary:** Proves the Orbit-Averaged Sczech Transfer Collapse Theorem (`12/12`, `18/18`, `10/10` pure-Eisenstein bases across $\mathbb{Z}[i], \mathcal{O}_{-7}, \mathbb{Z}[\omega]$), the Rotation-Dilation Boundary Rank Dichotomy (`11/11` exact match), and the Central-Involution $L^* = +1$ Parity Selection Law. Generates characteristic-$0$ cuspidal Bianchi cohomology $H^2_{\mathrm{cusp}}$ on `10/11` manifolds (100% cuspidal surjection on four), extracts `24/24` exact Frobenius traces of non-base-change elliptic curves via direct bar-resolution $2$-cocycle Hecke operators without Poincaré duality, and constructs a unimodular Dwyer $\mathrm{UT}_4(\mathbb{Q})$ triple Massey basis for $H^2(S^3 \setminus 6_2^3, \mathbb{Z})$.

---

## 05. Pure-Integer Sczech Cup Products in Torsion Bianchi Cohomology, Unliftable Non-Eisenstein Mod-$q$ Eigenclasses, and the Orthogonal Root-Number Selection Law

- **Directory:** [`preprints/05-bianchi-sczech-torsion-and-bsd/`](preprints/05-bianchi-sczech-torsion-and-bsd/README.md)
- **Files:** [LaTeX](preprints/05-bianchi-sczech-torsion-and-bsd/bianchi_sczech_torsion_and_bsd.tex) · [Figure 7](preprints/05-bianchi-sczech-torsion-and-bsd/figures/fig7_bianchi_torsion_and_bsd.pdf)
- **Lean 4 (isolated package `paper05`, requires `paper04`, Palomar / Comparator):** [`lean/ComparatorChallenges/Paper5.lean`](preprints/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.lean), [`lean/ComparatorChallenges/Paper5.json`](preprints/05-bianchi-sczech-torsion-and-bsd/lean/ComparatorChallenges/Paper5.json), [`lean/Paper5/Solution.lean`](preprints/05-bianchi-sczech-torsion-and-bsd/lean/Paper5/Solution.lean) (`10` headline theorems) + [`lean/Paper5/TorsionAndLValues.lean`](preprints/05-bianchi-sczech-torsion-and-bsd/lean/Paper5/TorsionAndLValues.lean) (`6` lemmas importing `Paper4.BianchiCupProducts`; `26` kernel declarations total, audited by [`lean/scripts/Audit.lean`](preprints/05-bianchi-sczech-torsion-and-bsd/lean/scripts/Audit.lean))
- **Python verification:** [`bianchi_torsion_and_lvalues.py`](python/src/ecdlp_barriers/bianchi_torsion_and_lvalues.py), [`audit_bianchi_torsion_and_lvalues.py`](python/scripts/audit_bianchi_torsion_and_lvalues.py)

**Summary:** Achieves **100% surjection** of pure-integer Sczech cup products onto mod-$q$ torsion Bianchi cohomology $H^2(\Gamma_{\mathfrak{p}}, \mathbb{F}_q)$ on five manifolds spanning $\mathbb{Z}[\omega], \mathbb{Z}[i], \mathcal{O}_{-7}$, including unliftable, conjugate-asymmetric, non-Eisenstein Scholze torsion eigenclasses proved **absolutely irreducible over $\overline{\mathbb{F}}_q$** via the Two-Prime Criterion on acuspidal $\mathbb{Z}[i]$ levels $5+2i$ ($q = 3$) and $6+i$ ($q = 5$, $5 \nmid 37 \pm 1$). Proves Universal Multiplicity-Free Orthogonal Root-Number Vanishing ($\operatorname{Hom}_{G_2}(\bigwedge^2 V_0, \mathbf{1}) = 0$) across $A_5$, $S_4 \times C_2$, and $S_3 \times S_3$, and establishes odd-prime Lutz Mordell–Weil rank $\ge 1$ certificates ($13^2, 17^2, 29^2$) alongside $K_1$-Bessel central $L$-value evaluations separating all `8/8` Sczech-hit curves ($\varepsilon = +1, L > 0$) from all `3/3` symmetry-allowed missed $V_3\varepsilon$ curves ($\varepsilon = -1, L = 0$, $\operatorname{rank} \ge 1$) and the local $(1+i)$ Steinberg dichotomy.

---

## 06. Universal Infinitesimal-Flag Elliptic $\mathrm{SL}_3(\mathcal{O}_K)$ $2$-Cocycles, Complex Projective Shintani Telescoping, and Critical $L$-Values of Non-Abelian Degree-6 Number Fields

- **Directory:** [`preprints/06-higher-rank-elliptic-sczech-cocycles/`](preprints/06-higher-rank-elliptic-sczech-cocycles/README.md)
- **Files:** [LaTeX](preprints/06-higher-rank-elliptic-sczech-cocycles/higher_rank_elliptic_sczech_cocycles.tex) · [Figure 8](preprints/06-higher-rank-elliptic-sczech-cocycles/figures/fig8_higher_rank_sl3_shintani.pdf)
- **Lean 4 (isolated package `paper06`, requires `paper05`):** [`lean/Paper6/HigherRankSczech.lean`](preprints/06-higher-rank-elliptic-sczech-cocycles/lean/Paper6/HigherRankSczech.lean) (`17` public / `29` kernel theorem declarations, audited by [`lean/scripts/Audit.lean`](preprints/06-higher-rank-elliptic-sczech-cocycles/lean/scripts/Audit.lean))
- **Python verification:** [`higher_rank_sczech.py`](python/src/ecdlp_barriers/higher_rank_sczech.py), [`audit_higher_rank_sczech.py`](python/scripts/audit_higher_rank_sczech.py), [`test_higher_rank_sczech.py`](python/tests/test_higher_rank_sczech.py)

**Summary:** Constructs a universal infinitesimal-flag elliptic $2$-cocycle $\Psi^{(3)}$ on $\mathrm{SL}_3(\mathcal{O}_K)$ for $\mathcal{O}_K \in \{\mathbb{Z}[\omega], \mathbb{Z}[i]\}$ via a formal-Laurent kernel $K_\varepsilon \in K$ satisfying the $4$-term Plücker cocycle law pointwise on $\mathcal{O}_K^3\setminus\{0\}$ (including all singular hyperplanes and lines). Proves a pointwise Complex 2D Projective Shintani Telescoping theorem in $\mathbb{P}^2(\mathbb{C})$ requiring neither real cones nor Diophantine small-divisor bounds, establishes $\mathbb{Z}^2$-bilinearity and conjugation invariance for the induced $H^2$ torus pairing on Kazhdan Property (T) congruence subgroups $\Gamma(\pi) \subset \mathrm{SL}_3(\mathcal{O}_K)$, proves an infinite $2$-parameter family of cubic norm-$1$ units, and corroborates five degree-$6$ signature-$(0,3)$ critical Hecke $L$-value locks—including a genuinely irreducible non-base-change $\mathrm{GL}_3/\mathbb{Q}(i)$ $S_3$ field and a non-trivial central vanishing of analytic rank $\ge 1$ with non-real root number.
