# Manuscript Catalogue (`CONTENTS.md`)

**6 manuscripts · 7 publication figures · 118 zero-`sorry` Lean 4.36.0 proof modules (`3,763` kernel theorem declarations) · 42 SHA-256-certified datasets · 33 automated tests.**

---

## 00. Counting mixed conic sections on elliptic curves and traces in a genus-two family

- **Directory:** [`preprints/00-mixed-conic-sections-genus-two/`](preprints/00-mixed-conic-sections-genus-two/README.md)
- **Files:** [PDF](preprints/00-mixed-conic-sections-genus-two/paper.pdf) · [LaTeX](preprints/00-mixed-conic-sections-genus-two/paper.tex) · [Proof index](preprints/00-mixed-conic-sections-genus-two/FORMAL_PROOFS.txt) · [Prior-art audit](preprints/00-mixed-conic-sections-genus-two/prior_art_audit.txt) · [Interactive visual explainer](preprints/00-mixed-conic-sections-genus-two/visual_explainer/index.html)
- **Lean 4:** `116` modules imported by [`lean/TraceCriterion.lean`](lean/TraceCriterion.lean) (`3,473` kernel-checked theorem declarations, audited by [`lean/scripts/AuditPaper0.lean`](lean/scripts/AuditPaper0.lean))
- **Python verification:** [`python/paper0_conic_sections/sextic_zeta_reconstruction.py`](python/paper0_conic_sections/sextic_zeta_reconstruction.py) (`7,398` models, `14,796` direct point counts)

**Summary:** Characterizes when six points with rational abscissae on an elliptic curve form a reducible conic, counts these configurations over finite fields, relates their distribution on `secp256k1` to point counts and all-degree zeta series on a family of genus-two curves, and proves that four geometrically distinct genus-two curves have identical point counts over every finite extension of the `secp256k1` base field.

---

## 01. Structural Obstructions for Selected Classical Approaches to Prime-Field `secp256k1`-Class Elliptic Curve Discrete Logarithms

- **Directory:** [`preprints/01-secp256k1-classical-barriers/`](preprints/01-secp256k1-classical-barriers/README.md)
- **Files:** [PDF](preprints/01-secp256k1-classical-barriers/secp256k1_classical_barriers.pdf) · [LaTeX](preprints/01-secp256k1-classical-barriers/secp256k1_classical_barriers.tex)
- **Lean 4:** Supporting algebraic lemmas in [`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean)
- **Python verification:** [`python/src/ecdlp_barriers/barriers.py`](python/src/ecdlp_barriers/barriers.py), [`blueprint_closures.py`](python/src/ecdlp_barriers/blueprint_closures.py), [`cross_trace.py`](python/src/ecdlp_barriers/cross_trace.py), [`sublinear_eval.py`](python/src/ecdlp_barriers/sublinear_eval.py)

**Summary:** Systematizes structural barriers for selected classical ECDLP approaches across Closures A–H (étale/connected obstruction, target-order law, isogeny/cover constraints, Solinas & symmetrized-Semaev Coppersmith invariance, conditional Mazur torsion obstruction, Kummer fiber equivariance, projective adjunction rigidity, $r \le 3$ AM–GM bound, 2-isogeny $\mathrm{SU}(2)$ collapse, Mellin thermalization) and Programs I–III (Picard–Fuchs jet closure & restricted $\widetilde{O}(n^{2/3})$ Cauchy displacement trade-off; faithful finite-dimensional elliptic monoid bound $\dim_{\mathbb{F}_p}(A) \ge \operatorname{ord}_n(p)$, multi-twist Galois orthogonality, Néron–Tate/Somos-4 growth, $X_0(27)$ Tate shattering; $S_3/S_4$ grading, F4 separation, amortized $r$-SUM threshold, Parseval bounds, and Wagner $k$-tree obstructions). Explicitly scoped to stated models without claiming exhaustiveness.

---

## 02. Holomorphic Elliptic-Unit Reciprocity Symbols, Modular Rigidity, and Hyperbolic Link Invariants

- **Directory:** [`preprints/02-holomorphic-elliptic-reciprocity/`](preprints/02-holomorphic-elliptic-reciprocity/README.md)
- **Files:** [PDF](preprints/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.pdf) · [LaTeX](preprints/02-holomorphic-elliptic-reciprocity/holomorphic_elliptic_reciprocity.tex) · Figures 1–4 in [`figures/`](preprints/02-holomorphic-elliptic-reciprocity/figures/)
- **Lean 4:** Waves 1–11 in [`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean)
- **Python verification:** [`reciprocity.py`](python/src/ecdlp_barriers/reciprocity.py), [`bianchi_knots.py`](python/src/ecdlp_barriers/bianchi_knots.py), [`audit_bianchi_homomorphisms_and_knots.py`](python/scripts/audit_bianchi_homomorphisms_and_knots.py), [`audit_euclidean_extremality_and_shortcuts.py`](python/scripts/audit_euclidean_extremality_and_shortcuts.py)

**Summary:** Introduces the weight-$0$ meromorphic translate-defect symbol $\mathcal{D}_{E,U}(a, c)$ obeying universal zero-constant reciprocity ($\mathcal{D}/c + \mathcal{D}/a = 0$). For $\mathcal{J}_{-3}(a,c) \in \mathbb{Z}[\omega]$, proves unconditional integrality, duplication-conjugation involution via finite Fourier self-duality, universal even and diagonal quasi-periodicity, an $O(\log N(c))$ Euclidean algorithm ($19/25$ hexagonal Voronoi contraction), and unconditional global extremality with unique exceptional norm $N(c) = 19$ (yielding unconditional pure-$\mathbb{F}_p$ unique lifting for $p \ge 11$). Classifies $X_0(N)$ modular rigidity across all $N \ge 3$ with an exact three-term residue-jump theorem for $N \ge 7$ (resonances at $N = 7, 8$), proves Chowla–Selberg Fourier peaks and an $O(\ln^2 n)$ mixed weight-$2$ variance bound giving an $O(\log^3 n(\log\log n + \log(1/\delta)))$ Kitaev oracle reduction, and establishes $O(\log\|\gamma\|)$ pure-integer linking formulas for the Figure-Eight Knot ($4_1$), Whitehead Link ($5_1^2$), and Borromean Rings ($6_2^3$).

---

## 03. Universal Elliptic Sczech $1$-Cocycles, Pure-Integer $D = -7$ Reciprocity, and Complete $O(\log\|\gamma\|)$ Linking Formulas for All Arithmetic Two-Bridge Links

- **Directory:** [`preprints/03-universal-bianchi-sczech-cocycles/`](preprints/03-universal-bianchi-sczech-cocycles/README.md)
- **Files:** [PDF](preprints/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.pdf) · [LaTeX](preprints/03-universal-bianchi-sczech-cocycles/universal_bianchi_sczech_cocycles.tex) · [Figure 5](preprints/03-universal-bianchi-sczech-cocycles/figures/fig5_universal_two_bridge_links.pdf)
- **Lean 4:** Wave 12 in [`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean)
- **Python verification:** [`universal_sczech.py`](python/src/ecdlp_barriers/universal_sczech.py), [`audit_universal_sczech_and_two_bridge.py`](python/scripts/audit_universal_sczech_and_two_bridge.py)

**Summary:** Proves $\int_E F_2\,dA = 0$ on every complex elliptic curve via a doubling argument and constructs the exact $G_2^*(\Lambda)$-corrected scalar Sczech $1$-cocycle globally on $\mathrm{SL}_2(\mathrm{End}(E))$ across arbitrary class numbers $h_K \ge 1$ and non-CM curves (`384/384` 42-digit checks). Establishes pure-algebraic $D = -7$ reciprocity $\mathcal{K}_{-7} \in \mathcal{O}_{-7}$ ($G_{2,\mathrm{alg}}^* = +1$, $4/7$ Voronoi bound, `1,424` Schreier checks, `18/18` pure-Eisenstein cusp rank), completes $O(\log\|\gamma\|)$ linking formulas for all four arithmetic two-bridge hyperbolic links ($4_1, 5_1^2, 6_2^2, 6_3^2$), and proves universal Gaussian unipotent quasi-periodicity and imaginary-branch integrality.

---

## 04. Cup Products of Pure-Integer Elliptic Sczech Cocycles into Cuspidal Bianchi Cohomology and Direct Bar-Resolution Hecke Extraction

- **Directory:** [`preprints/04-bianchi-sczech-cup-products-cuspidal/`](preprints/04-bianchi-sczech-cup-products-cuspidal/README.md)
- **Files:** [LaTeX](preprints/04-bianchi-sczech-cup-products-cuspidal/bianchi_sczech_cup_products_cuspidal.tex) · [Figure 6](preprints/04-bianchi-sczech-cup-products-cuspidal/figures/fig6_bianchi_sczech_cup_products.pdf)
- **Lean 4:** Wave 13 in [`lean/TraceCriterion/ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean)
- **Python verification:** [`bianchi_cup_products.py`](python/src/ecdlp_barriers/bianchi_cup_products.py), [`audit_bianchi_cup_products.py`](python/scripts/audit_bianchi_cup_products.py)

**Summary:** Proves the Orbit-Averaged Sczech Transfer Collapse Theorem (`12/12`, `18/18`, `10/10` pure-Eisenstein bases across $\mathbb{Z}[i], \mathcal{O}_{-7}, \mathbb{Z}[\omega]$), the Rotation-Dilation Boundary Rank Dichotomy (`11/11` exact match), and the Central-Involution $L^* = +1$ Parity Selection Law. Generates characteristic-$0$ cuspidal Bianchi cohomology $H^2_{\mathrm{cusp}}$ on `10/11` manifolds (100% cuspidal surjection on four), extracts `24/24` exact Frobenius traces of non-base-change elliptic curves via direct bar-resolution $2$-cocycle Hecke operators without Poincaré duality, and constructs a unimodular Dwyer $\mathrm{UT}_4(\mathbb{Q})$ triple Massey basis for $H^2(S^3 \setminus 6_2^3, \mathbb{Z})$.

---

## 05. Pure-Integer Sczech Cup Products in Torsion Bianchi Cohomology, Unliftable Non-Eisenstein Mod-$q$ Eigenclasses, and the Orthogonal Root-Number Selection Law

- **Directory:** [`preprints/05-bianchi-sczech-torsion-and-bsd/`](preprints/05-bianchi-sczech-torsion-and-bsd/README.md)
- **Files:** [LaTeX](preprints/05-bianchi-sczech-torsion-and-bsd/bianchi_sczech_torsion_and_bsd.tex) · [Figure 7](preprints/05-bianchi-sczech-torsion-and-bsd/figures/fig7_bianchi_torsion_and_bsd.pdf)
- **Lean 4 (Palomar / Comparator):** [`lean/ComparatorChallenges/Paper5.lean`](lean/ComparatorChallenges/Paper5.lean), [`lean/ComparatorChallenges/Paper5.json`](lean/ComparatorChallenges/Paper5.json), [`lean/TraceCriterion/Paper5Solution.lean`](lean/TraceCriterion/Paper5Solution.lean) (`10` headline theorems) + Wave 14 in [`ClassicalBarrierClosures.lean`](lean/TraceCriterion/ClassicalBarrierClosures.lean)
- **Python verification:** [`bianchi_torsion_and_lvalues.py`](python/src/ecdlp_barriers/bianchi_torsion_and_lvalues.py), [`audit_bianchi_torsion_and_lvalues.py`](python/scripts/audit_bianchi_torsion_and_lvalues.py)

**Summary:** Achieves **100% surjection** of pure-integer Sczech cup products onto mod-$q$ torsion Bianchi cohomology $H^2(\Gamma_{\mathfrak{p}}, \mathbb{F}_q)$ on five manifolds spanning $\mathbb{Z}[\omega], \mathbb{Z}[i], \mathcal{O}_{-7}$, including unliftable, conjugate-asymmetric, non-Eisenstein Scholze torsion eigenclasses proved **absolutely irreducible over $\overline{\mathbb{F}}_q$** via the Two-Prime Criterion on acuspidal $\mathbb{Z}[i]$ levels $5+2i$ ($q = 3$) and $6+i$ ($q = 5$, $5 \nmid 37 \pm 1$). Proves Universal Multiplicity-Free Orthogonal Root-Number Vanishing ($\operatorname{Hom}_{G_2}(\bigwedge^2 V_0, \mathbf{1}) = 0$) across $A_5$, $S_4 \times C_2$, and $S_3 \times S_3$, and establishes odd-prime Lutz Mordell–Weil rank $\ge 1$ certificates ($13^2, 17^2, 29^2$) alongside $K_1$-Bessel central $L$-value evaluations separating all `8/8` Sczech-hit curves ($\varepsilon = +1, L > 0$) from all `3/3` symmetry-allowed missed $V_3\varepsilon$ curves ($\varepsilon = -1, L = 0$, $\operatorname{rank} \ge 1$) and the local $(1+i)$ Steinberg dichotomy.
