# [Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity](holomorphic_elliptic_reciprocity.tex)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Main Manuscript (journal-focused core):** [PDF](holomorphic_elliptic_reciprocity.pdf) · [LaTeX source](holomorphic_elliptic_reciprocity.tex) · Figures [`fig1_residue_jumps.pdf`](figures/fig1_residue_jumps.pdf), [`fig2_jplus_height_spectrum.pdf`](figures/fig2_jplus_height_spectrum.pdf)  
**Buildable Companion Documents (extracted without deletion):**
- [PDF](companions/fourier_asymptotics_and_variance.pdf) · [`companions/fourier_asymptotics_and_variance.tex`](companions/fourier_asymptotics_and_variance.tex) — Chowla–Selberg Fourier asymptotics, $L^4$ multiplicative moments, and $O(\ln^2 n)$ variance upper bound (pure analytic number theory; Figure [`fig3_kitaev_fourier_scaling.pdf`](figures/fig3_kitaev_fourier_scaling.pdf))
- [PDF](companions/bianchi_cocycles_and_link_abelianization.pdf) · [`companions/bianchi_cocycles_and_link_abelianization.tex`](companions/bianchi_cocycles_and_link_abelianization.tex) — Eisenstein Sczech $1$-cocycles on $\Gamma(2\theta)$ and $\Gamma(2(1+i))$, Gaussian $\mathcal{K}_{-4}$ integrality, and $O(\log\|\gamma\|)$ abelianization of arithmetic link groups $4_1, 5_1^2, 6_2^3$ (Figure [`fig4_bianchi_knot_linking.pdf`](figures/fig4_bianchi_knot_linking.pdf))
- [PDF](companions/secp256k1_oracle_and_deformation_notes.pdf) · [`companions/secp256k1_oracle_and_deformation_notes.tex`](companions/secp256k1_oracle_and_deformation_notes.tex) — Cryptographic interface notes: generic median-of-means Fourier phase-unwrapping oracle reduction, $256$-bit `secp256k1` forward evaluation benchmarks, Picard–Fuchs jet closure, and the open `secp256k1` evaluator frontier

**Historical `v3.0.2` Omnibus Snapshot (preserved untouched):** [`archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf`](archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf) · [`archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.tex`](archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.tex)

## Abstract (Main Manuscript)

We introduce a weight-$0$ meromorphic elliptic reciprocity symbol $\mathcal{D}_{E,U}(a,c)$ attached to any complex elliptic curve $E/\mathbb{C}$ marked by a non-$2$-torsion point $U \in E[N]$ ($N \ge 3$). Comparing the cross-trace of $f_U(z) = y(z)/(x(z) - x_U)$ against its $\pm U$-translates cancels the principal residue at $O$ and yields the homogeneous (zero-constant) reciprocity law $\mathcal{D}_{E,U}(a,c)/c + \mathcal{D}_{E,U}(c,a)/a = 0$, together with a universal radical-free algebraic $\pm U$-average formula over arbitrary Weierstrass curves $y^2 = x^3 + Ax + B$. On $E_1 : y^2 = x^3 + 1$ with $U \in \ker[1-\omega]^*$, the normalized symbol $\mathcal{J}_{-3}(a,c) = \mathcal{D}_{E_1,U}(a,c)/(3\sqrt{-3}\,c)$ satisfies $\mathbb{Z}[\omega]$-integrality, a closed form at $a = 2$, a duplication-conjugation involution via finite Fourier self-duality, two linear quasi-periodicity laws, and an $O(\log N(c))$ Euclidean algorithm with norm contraction $19/25$ (from a parametric hexagonal Voronoi family $\rho(u) = (3+u^2)/4$). We prove global extremality $|\mathcal{J}_{-3}(a,c)| \le |\mathcal{J}_{-3}(2,c)|$ with strict uniqueness of the six extremal classes for $N(c) > 19$ ($N(c) = 19$ being the unique exceptional norm) and deduce unique mod-$p$ Voronoi lifting for all $p \equiv 1 \pmod 3$, $p \ge 13$. Finally, we classify modular rigidity over $X_1(N)$ across all $N \ge 3$: the symbol descends to $X_0(N)$ for all admissible $(a,c)$ if and only if $N \in \{3, 4, 6\}$ (constancy at $N = 3$, identical vanishing at $N = 4$), while for every $N \ge 5$ there exist admissible $(a, c)$ making it non-constant on $X_1(N)$, governed at $k = 1$ ($N \ge 7$) by an explicit three-term residue-jump expansion with resonances at $N = 7, 8$, and at every primitive diamond conjugate $k \in (N/3, N/2)$ by the holomorphic cusp limit $7c(c+1)(\tfrac{1}{2}-\tfrac{k}{N}) + O(q^{1/N})$. We also record numerical extensions across all five norm-Euclidean CM rings (including split-$3$ symbols for $D = -8, -11$) and all seven odd class-number-$1$ Heegner fields.

## Verification (100% Standalone — Zero Dependencies on Other Papers)

This directory is completely self-contained: neither its Lean 4 package nor its standalone Python verifier imports anything from any other manuscript or package in the repository.

### Lean 4 (`v4.36.0`)
Standalone Lake package in [`lean/`](lean/) (`paper02`, library `Paper2`, depending **solely on Mathlib** — zero dependencies on other papers in the repository):
- [`lean/Paper2/HolomorphicReciprocity.lean`](lean/Paper2/HolomorphicReciprocity.lean) (`45` public theorems / `149` kernel declarations: `27` supporting lemmas for the main manuscript with parametric curve variables across all general algebraic identities and zero decimal tactic approximations, `10` for the Fourier/variance companion, and `8` for the Bianchi cocycles companion, exporting `m2mul`, `m2inv`, `m2comm` to Paper 03). Lean checks algebraic identities, universal arithmetic constructions, and finite real inequalities only; all complex-analytic, residue, modular, and computational-base-case arguments are proved on paper or certified in exact-integer Python.

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

*(Inside this repository, `lakefile.toml` sets `packagesDir = "../../../.lake/packages"` to share the Mathlib cache with sibling preprints. If you copy `preprints/02-holomorphic-elliptic-reciprocity/` into a standalone archive, simply remove that single `packagesDir` line and run `lake exe cache get && lake build && lake env lean scripts/Audit.lean`.)*

### Standalone Python Verification (Pure Standard Library — Zero Third-Party or Repo Imports)
[`verify_paper02.py`](verify_paper02.py) requires **only Python 3.10+ standard library** (zero `pip` installs, zero imports from `ecdlp_barriers` or any other paper, and enforces assertions enabled) and certifies the core main-manuscript computational claims across 6 stages:
1. the 23-pair complex-analytic Jacobi-theta cross-check (max observed error $8.46 \times 10^{-15}$, checked $< 10^{-13}$);
2. the exhaustive $N(c) \le 2{,}500$ Theorem 3.10 extremality base case ($752$ primary moduli, $875{,}772$ coprime pairs, both directions of extremizer characterization, exact $6 + 6$ ties on $c = 3 - 2\omega$ and $c = 5 + 2\omega$);
3. Tables 1–2 ($109{,}638$ Table 1 classes with exact zeros, RMS, $\max/\sqrt{p}$, involution, extremality, and Voronoi inclusion + $2{,}172$ Table 2 exact Eisenstein classes with involution, zeros, norm sums, and both extremizer directions) plus $240$ pure-$\mathbb{F}_p$ checks across $n = 31, 79$ and $6$ pairwise non-isomorphic twists $E_b/\mathbb{F}_p$ ($b \in \{2, 3, 5, 7, 13, 17\}$, including anomalous $n = p = 19, 37$);
4. the level-$6$ classical Dedekind-sum identity (Remark 4.4): $\mathcal{I}_3(a, c) = \mathcal{F}_3(a, c)$ on $792$ odd pairs ($5 \le c < 50$, $\gcd(c, 6) = 1$, $0 < a < 6c$, $\gcd(a, 6c) = 1$) and the shifted identity $\mathcal{I}_3(a, c) = \mathcal{F}_3(a + 3c, c)$ on $396$ even pairs ($5 \le c < 50$, $\gcd(c, 6) = 1$, $0 < a < 3c$, $\gcd(a, 3c) = 1$, $2 \mid a$);
5. Theorem 4.3 ($N = 3$ sharpness, exact formal series $N = 5\ldots 24$, complete $X_1(N)$ diamond-conjugate holomorphicity dichotomy for all $5 \le N \le 30$: $46$ holomorphic + $90$ polar, and $\mathbb{F}_{379}$ $N = 5$ obstruction);
6. extended CM censuses for split-$3$ norm-Euclidean rings $D = -8, -11$ ($17$ and $23$ moduli up to $\pm 1$, $390 + 500$ classes) and ramified Galois-trace symbols across all $7$ odd Heegner fields $D \in \{-3, -7, -11, -19, -43, -67, -163\}$ (Table 3).
*(Supplementary empirical companion items—the archived $21{,}912$-label Gaussian height summary, the Figure 2(a) untranslated cross-trace benchmark curve, and the archived Table 2 complex-analytic floating-point distance column—reside in the shared repository result archives in `python/results/` and plotting script `python/scripts/generate_paper2_figures.py`.)*

```bash
# Full standalone certification (~78s, strict isolated Python mode)
python3 -I verify_paper02.py

# Fast smoke test (~3s)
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
@misc{Neon2026HolomorphicReciprocity,
  author       = {{Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3}},
  title        = {Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/02-holomorphic-elliptic-reciprocity}}
}
```
