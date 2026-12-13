# [Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity](holomorphic_elliptic_reciprocity.tex)

**Author:** Mihai Cvasnievschi *(with AI research/drafting assistance from Gemini 4 Neon and independent review by OpenAI GPT Astra 6.3)*  
**Main Manuscript (journal-focused core):** [PDF](holomorphic_elliptic_reciprocity.pdf) · [LaTeX source](holomorphic_elliptic_reciprocity.tex) · Figures [`fig1_residue_jumps.pdf`](figures/fig1_residue_jumps.pdf), [`fig2_jplus_height_spectrum.pdf`](figures/fig2_jplus_height_spectrum.pdf)  
**Buildable Companion Documents (extracted without deletion):**
- [PDF](companions/fourier_asymptotics_and_variance.pdf) · [`companions/fourier_asymptotics_and_variance.tex`](companions/fourier_asymptotics_and_variance.tex) — Chowla–Selberg Fourier asymptotics, $L^4$ multiplicative moments, and $O(\ln^2 n)$ variance upper bound (pure analytic number theory; Figure [`fig3_kitaev_fourier_scaling.pdf`](figures/fig3_kitaev_fourier_scaling.pdf))
- [PDF](companions/bianchi_cocycles_and_link_abelianization.pdf) · [`companions/bianchi_cocycles_and_link_abelianization.tex`](companions/bianchi_cocycles_and_link_abelianization.tex) — Eisenstein Sczech $1$-cocycles on $\Gamma(2\theta)$ and $\Gamma(2(1+i))$, Gaussian $\mathcal{K}_{-4}$ integrality, and $O(\log\|\gamma\|)$ abelianization of arithmetic link groups $4_1, 5_1^2, 6_2^3$ (Figure [`fig4_bianchi_knot_linking.pdf`](figures/fig4_bianchi_knot_linking.pdf))
- [PDF](companions/secp256k1_oracle_and_deformation_notes.pdf) · [`companions/secp256k1_oracle_and_deformation_notes.tex`](companions/secp256k1_oracle_and_deformation_notes.tex) — Cryptographic interface notes: generic median-of-means Fourier phase-unwrapping oracle reduction, $256$-bit `secp256k1` forward evaluation benchmarks, Picard–Fuchs jet closure, and the open `secp256k1` evaluator frontier

**Historical `v3.0.2` Omnibus Snapshot (preserved untouched):** [`archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf`](archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf) · [`archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.tex`](archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.tex)

## Abstract (Main Manuscript)

We introduce a weight-$0$ meromorphic elliptic reciprocity symbol $\mathcal{D}_{E,U}(a,c)$ attached to any complex elliptic curve $E/\mathbb{C}$ marked by a non-$2$-torsion point $U \in E[N]$ ($N \ge 3$). Comparing the cross-trace of $f_U(z) = y(z)/(x(z) - x_U)$ against its $\pm U$-translates cancels the principal residue at $O$ and yields the homogeneous (zero-constant) reciprocity law $\mathcal{D}_{E,U}(a,c)/c + \mathcal{D}_{E,U}(c,a)/a = 0$. On $E_1 : y^2 = x^3 + 1$ with $U \in \ker[1-\omega]^*$, the normalized symbol $\mathcal{J}_{-3}(a,c) = \mathcal{D}_{E_1,U}(a,c)/(3\sqrt{-3}\,c)$ satisfies $\mathbb{Z}[\omega]$-integrality, a closed form at $a = 2$, a duplication-conjugation involution via finite Fourier self-duality, two linear quasi-periodicity laws, and an $O(\log N(c))$ Euclidean algorithm with norm contraction $19/25$. We prove global extremality $|\mathcal{J}_{-3}(a,c)| \le |\mathcal{J}_{-3}(2,c)|$ with strict uniqueness of the six extremal classes for $N(c) > 19$ ($N(c) = 19$ being the unique exceptional norm) and deduce unique mod-$p$ Voronoi lifting for $p \ge 13$. Finally, we classify modular rigidity over $X_1(N)$ across all $N \ge 3$, retaining descent to $X_0(N)$ at $N \in \{3, 4, 6\}$ (constancy at $N = 3$, identical vanishing at $N = 4$), exhibiting a two-generator obstruction to $X_0(5)$-descent at $N = 5$, and proving non-constancy for every $N \ge 5$ via an explicit three-term residue-jump expansion for all $N \ge 7$ with resonances at $N = 7, 8$.

## Verification (100% Standalone — Zero Dependencies on Other Papers)

This directory is completely self-contained: neither its Lean 4 package nor its standalone Python verifier imports anything from any other manuscript or package in the repository.

### Lean 4 (`v4.36.0`)
Standalone Lake package in [`lean/`](lean/) (`paper02`, library `Paper2`, depending **solely on Mathlib** — zero dependencies on other papers in the repository):
- [`lean/Paper2/HolomorphicReciprocity.lean`](lean/Paper2/HolomorphicReciprocity.lean) (`40` public theorems / `118` kernel declarations: `22` supporting lemmas for the main manuscript, `10` for the Fourier/variance companion, and `8` for the Bianchi cocycles companion, exporting `m2mul`, `m2inv`, `m2comm` to Paper 03). Lean checks algebraic identities and finite real inequalities only; all complex-analytic, residue, modular, and computational-base-case arguments are proved on paper or certified in exact-integer Python.

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

*(Inside this repository, `lakefile.toml` sets `packagesDir = "../../../.lake/packages"` to share the Mathlib cache with sibling preprints. If you copy `preprints/02-holomorphic-elliptic-reciprocity/` into a standalone archive, simply remove that single `packagesDir` line and run `lake exe cache get && lake build && lake env lean scripts/Audit.lean`.)*

### Standalone Python Verification (Pure Standard Library — Zero Third-Party or Repo Imports)
[`verify_paper02.py`](verify_paper02.py) requires **only Python 3.10+ standard library** (zero `pip` installs, zero imports from `ecdlp_barriers` or any other paper) and certifies all main-manuscript computational claims: the 23-pair complex-analytic Jacobi-theta cross-check, the exhaustive $N(c) \le 2{,}500$ Theorem 3.10 extremality base case ($752$ primary moduli, $875{,}772$ coprime pairs, unique exceptional norm $19$), Tables 1–2 ($109{,}638 + 2{,}172$ classes plus pure-$\mathbb{F}_p$ checks), and Theorem 4.3 ($N = 3$ sharpness, exact formal series $N = 5\ldots 24$, and $\mathbb{F}_{379}$ $N = 5$ obstruction):

```bash
# Full standalone certification (~45s, strict isolated Python mode)
python3 -I verify_paper02.py

# Fast smoke test (~2s)
python3 -I verify_paper02.py --quick
```

### Shared Repository Companion Scripts & Figure Regeneration
```bash
cd ../../python
./reproduce.sh
python3 scripts/audit_euclidean_extremality_and_shortcuts.py
python3 scripts/audit_modular_cusp_series.py
python3 scripts/audit_bianchi_homomorphisms_and_knots.py
python3 scripts/generate_paper2_figures.py
```

## Citation

```bibtex
@misc{Cvasnievschi2026HolomorphicReciprocity,
  author       = {Mihai Cvasnievschi},
  title        = {Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity},
  year         = {2026},
  note         = {Prepared with AI assistance from Gemini 4 Neon and independent review by OpenAI GPT Astra 6.3},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/02-holomorphic-elliptic-reciprocity}}
}
```
