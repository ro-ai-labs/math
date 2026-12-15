# [Holomorphic Elliptic-Unit Reciprocity Symbols, Global Extremality, and Modular Rigidity](holomorphic_elliptic_reciprocity.tex)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Main Manuscript (journal-focused core):** [PDF](holomorphic_elliptic_reciprocity.pdf) · [LaTeX source](holomorphic_elliptic_reciprocity.tex) · Figures [`fig1_residue_jumps.pdf`](figures/fig1_residue_jumps.pdf), [`fig2_jplus_height_spectrum.pdf`](figures/fig2_jplus_height_spectrum.pdf)  
**Buildable Companion Documents (extracted without deletion):**
- [PDF](companions/fourier_asymptotics_and_variance.pdf) · [`companions/fourier_asymptotics_and_variance.tex`](companions/fourier_asymptotics_and_variance.tex) — Chowla–Selberg Fourier asymptotics, $L^4$ multiplicative moments, and $O(\ln^2 n)$ variance upper bound (pure analytic number theory; Figure [`fig3_kitaev_fourier_scaling.pdf`](figures/fig3_kitaev_fourier_scaling.pdf))
- [PDF](companions/bianchi_cocycles_and_link_abelianization.pdf) · [`companions/bianchi_cocycles_and_link_abelianization.tex`](companions/bianchi_cocycles_and_link_abelianization.tex) — Eisenstein Sczech $1$-cocycles on $\Gamma(2\theta)$ and $\Gamma(2(1+i))$, Gaussian $\mathcal{K}_{-4}$ integrality, and $O(\log\|\gamma\|)$ abelianization of arithmetic link groups $4_1, 5_1^2, 6_2^3$ (Figure [`fig4_bianchi_knot_linking.pdf`](figures/fig4_bianchi_knot_linking.pdf))
- [PDF](companions/secp256k1_oracle_and_deformation_notes.pdf) · [`companions/secp256k1_oracle_and_deformation_notes.tex`](companions/secp256k1_oracle_and_deformation_notes.tex) — Cryptographic interface notes: generic median-of-means Fourier phase-unwrapping oracle reduction, $256$-bit `secp256k1` forward evaluation benchmarks, Picard–Fuchs jet closure, and the open `secp256k1` evaluator frontier

**Historical `v3.0.2` Omnibus Snapshot (preserved untouched):** [`archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf`](archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf) · [`archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.tex`](archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.tex)

## Abstract (Main Manuscript)

We study the arithmetic, global extremality, large-value inverse structure, and modular rigidity of a weight-$0$ meromorphic elliptic reciprocity symbol $\mathcal{D}_{E,U}(a,c)$ attached to any complex elliptic curve $E/\mathbb{C}$ marked by a non-$2$-torsion point $U \in E[N]$ ($N \ge 3$). Comparing the cross-trace of $f_U(z) = y(z)/(x(z) - x_U)$ against its $\pm U$-translates isolates a $\bar{z}$-free, zero-sum weighted combination of shifted elliptic Dedekind sums (in the sense of Sczech) whose shared poles at $\{O, \pm U\}$ cancel identically, yielding the homogeneous (zero-constant) reciprocity law $\mathcal{D}_{E,U}(a,c)/c + \mathcal{D}_{E,U}(c,a)/a = 0$, a universal radical-free algebraic $\pm U$-average formula over arbitrary Weierstrass curves $y^2 = x^3 + Ax + B$, and at $N = 3$ the rational identity $G_U(P) + G_U(-P) = -1 + \psi_3(x)/((x-x_U)((x-x_U)^3 - 2(3x_U^2+A)(x-x_U) - 8y_U^2))$ giving the cyclotomic trace $G_U(V) + G_U(-V) = -1$ on $E[3]\setminus\langle U\rangle$ (realizing the $3$-torsion Weil pairing over $\mathbb{C}$). On $E_1 : y^2 = x^3 + 1$ with $U \in \ker[1-\omega]^*$, the normalized symbol $\mathcal{J}_{-3}(a,c) = \mathcal{D}_{E_1,U}(a,c)/(3\sqrt{-3}\,c)$ satisfies $\mathbb{Z}[\omega]$-integrality, a closed form at $a = 2$, a duplication-conjugation involution via finite Fourier self-duality, linear quasi-periodicity laws, and an $O(\log N(c))$ Euclidean algorithm with norm contraction $19/25$. Our core Eisenstein results establish: (i) global extremality $|\mathcal{J}_{-3}(a,c)| \le |\mathcal{J}_{-3}(2,c)| = |c - \epsilon_c|/(2\sqrt{3})$ with strict uniqueness of the six Shell-$1$ extremal classes for all $N(c) > 19$ ($N(c) = 19$ arising from a unit-shell collision with Shell $2$); (ii) exact closed forms on Shell $2$ ($\pm\theta$) and Shell $3$ ($4$, with periodic opposite class $-4$), the non-Shell-$1$ spectral gap $|\mathcal{J}_+(k,c)| \le (|c|+\sqrt{13})/6$ for $N(c) \notin \{133, 289\}$, strict Shell-$2$ runner-up dominance for all $N(c) > 1{,}873$, and unique single-residue mod-$p$ Voronoi lifting for $p \ge 13$ (and $p \ge 7$, $n > 3$ outside Shell $1$); and (iii) a general inverse theorem and complete asymptotic large-value classification for arbitrary thresholds $\delta > 0$: unified $(a, b)$-quasi-periodicity yields a sharp $\mathbb{P}^1(\mathbb{F}_3)$ active/inactive dichotomy across all minimal congruence classes $bk \equiv a \pmod c$ (prime or composite $c$, including $\gcd(a,b,c) > 1$), showing that $|\mathcal{J}_+(k,c)| \ge \delta\sqrt{N(c)}$ forces $bk \equiv a \pmod c$ with $N(a)N(b) \le B_0(\delta)$ uniformly in $c$, and for all sufficiently large $N(c)$ locks the minimal pair onto an active class obeying the sharp discrete bounds $N^*(a,b) \le \lfloor 1/(12\delta^2)\rfloor$ and $N(a)N(b) \le 4\lfloor 1/(12\delta^2)\rfloor \le 1/(3\delta^2)$ (attained at every Eisenstein norm $m$ along $c_t = 1 - 12mt$). We further classify all fundamental imaginary quadratic discriminants with a principal norm-$3$ prime ($D \in \{-3, -8, -11\}$), prove exact negative-identity closed forms and $\mathcal{O}_D$-integrality for $\mathcal{J}_{D,+}(-1, c)$ on $D = -8, -11$ together with algebraic failure of universal $k = -1$ extremality on $D = -11$ at $c = -2 + \tau_{11}$, $k = 2$, classify modular rigidity over $X_1(N)$ across all $N \ge 3$ ($X_0(N)$-descent iff $N \in \{3,4,6\}$, $N \ge 7$ three-term residue jumps, and holomorphic diamond conjugates for $k \in (N/3, N/2)$), prove that the rigid $N = 3$ symbol $\mathcal{I}_3(a, c)$ equals an explicit level-$6$ zero-constant classical Dedekind-sum combination, and record numerical extensions across all seven odd Heegner fields.

## Verification (100% Standalone — Zero Dependencies on Other Papers)

This directory is completely self-contained: neither its Lean 4 package nor its standalone Python verifier imports anything from any other manuscript or package in the repository.

### Lean 4 (`v4.36.0`)
Standalone Lake package in [`lean/`](lean/) (`paper02`, library `Paper2`, depending **solely on Mathlib** — zero dependencies on other papers in the repository):
- [`lean/Paper2/HolomorphicReciprocity.lean`](lean/Paper2/HolomorphicReciprocity.lean) (`60` public theorems / `494` kernel theorem declarations among `527` module constants: `42` supporting lemmas for the main manuscript with parametric curve variables across all general algebraic identities, zero decimal tactic approximations, the $D = -11$, $k = 2$ algebraic non-extremality certificate, $E_1$ four-torsion cancellation, Steps 2–3 of Theorem 4.5 conditional on the classical Dedekind axioms and Step 1 elliptic symbol laws, and the unified $(a,b)$ involution-dual shift factorizations, Euclidean matrix entry bounds, and Stage-2 inverse-theorem bootstrap & sharpness inequalities for Theorems 3.14–3.15; `10` for the Fourier/variance companion; and `8` for the Bianchi cocycles companion, exporting `m2mul`, `m2inv`, `m2comm` to Paper 03). Lean checks algebraic identities, universal arithmetic constructions, finite real inequalities, and the Theorem 4.5 Dedekind-reciprocity strong induction; all complex-analytic, residue, Weil-pairing orientation, differential-normalization, modular, Eisenstein strong-induction, Euclidean matrix-product assembly, and computational-base-case arguments are proved on paper or certified in exact-integer Python.

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

*(Inside this repository, `lakefile.toml` sets `packagesDir = "../../../.lake/packages"` to share the Mathlib cache with sibling preprints. If you copy `preprints/02-holomorphic-elliptic-reciprocity/` into a standalone archive, simply remove that single `packagesDir` line and run `lake exe cache get && lake build && lake env lean scripts/Audit.lean`.)*

### Standalone Python Verification (Pure Standard Library — Zero Third-Party or Repo Imports)
[`verify_paper02.py`](verify_paper02.py) requires **only Python 3.10+ standard library** (zero `pip` installs, zero imports from `ecdlp_barriers` or any other paper, and enforces assertions enabled) and certifies the core main-manuscript computational claims across 7 stages:
1. the 23-pair complex-analytic Jacobi-theta cross-check (max observed error $8.46 \times 10^{-15}$, checked $< 10^{-13}$);
2. the exhaustive $N(c) \le 2{,}500$ Theorems 3.10 and 3.12 base case ($752$ primary moduli, $875{,}772$ coprime pairs, exact integer radical comparisons with zero floating-point tolerances, both directions of Shell-1 extremizer characterization, exact $6 + 6$ ties on $c = 3 - 2\omega$ and $c = 5 + 2\omega$, $1{,}504$ Shell-2 + $1{,}504$ Shell-3 closed-form checks including the exact mod-$4\theta$ formula for $-4$, non-Shell-1 spectral gap exceptions strictly on Shell 3 at $N \in \{133, 289\}$, exact $M_2(c)$ beat/tie maxima at $N = 1{,}237$ / $1{,}873$ across $22$ beat, $47$ tie-only, and $53$ any-tie moduli) plus the orbit-reduced strict Shell-2 dominance extension on $2{,}500 < N(c) \le 4{,}489$ ($608$ primary moduli, $1{,}981{,}116$ coprime classes, $328{,}658$ $\{\mu_3, k \mapsto 2k^{-1}\}$-orbits outside $\mathcal{S}_1 \cup \mathcal{S}_2$, $0$ beats, $0$ ties);
3. Tables 1–2 ($109{,}638$ Table 1 classes with exact zeros, RMS, $\max/\sqrt{p}$, involution, extremality, and Voronoi inclusion + $2{,}172$ Table 2 exact Eisenstein classes with involution, zeros, norm sums, and both extremizer directions) plus $240$ positive-branch pure-$\mathbb{F}_p$ checks across $n = 31, 79$ and $6$ pairwise non-isomorphic twists $E_b/\mathbb{F}_p$ ($b \in \{2, 3, 5, 7, 13, 17\}$, including anomalous $n = p = 19, 37$) and the separate Remark 3.1 negative-branch check $\mathcal{D}(125, \alpha) \equiv 34 \pmod{43}$ on $E_7/\mathbb{F}_{43}$;
4. Theorem 4.5 (level-$6$ classical Dedekind-sum identity for $\mathcal{I}_3$): $\mathcal{I}_3(a, c) = \mathcal{F}_3(a, c)$ on $792$ odd pairs ($5 \le c < 50$, $\gcd(c, 6) = 1$, $0 < a < 6c$, $\gcd(a, 6c) = 1$), the shifted identity $\mathcal{I}_3(a, c) = \mathcal{F}_3(a + 3c, c)$ on $396$ even pairs ($5 \le c < 50$, $\gcd(c, 6) = 1$, $0 < a < 3c$, $\gcd(a, 3c) = 1$, $2 \mid a$), Case-4 half-slope invariance $\mathcal{I}_3(a + 9r, c + 6r) = \mathcal{I}_3(a, c)$ on all $44$ half-slope pairs ($5 \le c < 50$), and $44$ signed negative-denominator / zero-crossing regression checks;
5. Theorem 4.4 ($N = 3$ sharpness, exact formal series $N = 5\ldots 24$, complete $X_1(N)$ diamond-conjugate holomorphicity dichotomy for all $5 \le N \le 30$: $46$ holomorphic + $90$ polar, and $\mathbb{F}_{379}$ $N = 5$ obstruction);
6. Theorem 4.2 and Remark 4.3 extended CM checks (Table 3): numerical cross-check of the proved $k = -1$ closed forms across all odd moduli coprime to $\pi_3$ (up to $\pm 1$, $1 < N(c) \le 120$) on $D = -8$ ($41$ moduli, max err $2.4 \times 10^{-13}$) and $D = -11$ ($56$ moduli, max err $1.9 \times 10^{-13}$), general-$k$ split-$3$ censuses ($1 < N(c) \le 50$, $17$ and $23$ moduli up to $\pm 1$, $390 + 500$ classes, directly verifying both $D = -11$ competing witnesses $k = 2 \mapsto -\tau_{11}$ and $k = 22 \mapsto 4 - 2\tau_{11}$ plus the Remark 4.3(1) Gaussian example $\mathcal{K}_+(-1, 5) = 0, \mathcal{K}_+(\pm i, 5) = \pm 1$), and ramified Galois-trace symbols across all $7$ odd Heegner fields $D \in \{-3, -7, -11, -19, -43, -67, -163\}$;
7. Theorems 3.14 and 3.15 (unified $(a, b)$-quasi-periodicity and general Eisenstein inverse theorem): $238$ representative $(a, b)$ pairs spanning all $6$ unit classes $\epsilon_c \in \mu_6$, both parities, and all $\mathbb{P}^1(\mathbb{F}_3)$ active/inactive classes ($952$ exact shifts, including $30$ non-coprime composite-modulus triples $g = \gcd(a, b, c) > 1$), Stage-1 Euclidean matrix entry bounds $\|E_j\|_\infty \le 9|c_j|/|c_{j+1}|$ across $6{,}438$ prime/composite pairs (max ratio $2.816 \le 9$), exact sharpness $N(\mathcal{J}_+(ab^{-1}, 1-12mt)) = N(\mathcal{J}_+(b(a/2)^{-1}, 1-12mt)) = 12mt^2$ across all $36$ Eisenstein norms $m \le 100$ ($108$ checks), strict discrete shell locking at $\delta = 1/10$ on $N(c) = 14{,}503$ ($48/48$ classes in $N^* \in \{1, 3, 4, 7\}$, plus all $72$ classes at $\delta = 1/12$ inside $N^* \le 13$), and $5/5$ composite non-coprime classes at $g = 2 - \omega$ ($N^* = 49$).
*(Supplementary empirical companion items—the archived $21{,}912$-label Gaussian height summary, the Figure 2(a) untranslated cross-trace benchmark curve, and the archived Table 2 complex-analytic floating-point distance column—reside in the shared repository result archives in `python/results/` and plotting script `python/scripts/generate_paper2_figures.py`.)*

```bash
# Full standalone certification (~130s, machine-dependent, strict isolated Python mode)
python3 -I verify_paper02.py

# Fast smoke test (~3.3s)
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
