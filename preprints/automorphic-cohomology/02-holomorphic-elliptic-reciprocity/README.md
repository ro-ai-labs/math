# [Elliptic Reciprocity Symbols, Modular Curve Generators and Eisenstein Extremality](holomorphic_elliptic_reciprocity.tex)

**Author:** Gemini 4 Neon directed by Mihai Cvasnievschi and reviewed by OpenAI GPT Astra 6.3  
**Main Manuscript (journal-focused core):** [PDF](holomorphic_elliptic_reciprocity.pdf) · [LaTeX source](holomorphic_elliptic_reciprocity.tex) · Figures [`fig1_residue_jumps.pdf`](figures/fig1_residue_jumps.pdf), [`fig2_jplus_height_spectrum.pdf`](figures/fig2_jplus_height_spectrum.pdf)  
**Buildable Companion Documents (extracted without deletion):**
- [PDF](companions/fourier_asymptotics_and_variance.pdf) · [`companions/fourier_asymptotics_and_variance.tex`](companions/fourier_asymptotics_and_variance.tex) — Chowla–Selberg Fourier asymptotics, $L^4$ multiplicative moments, and $O(\ln^2 n)$ variance upper bound (pure analytic number theory; Figure [`fig3_kitaev_fourier_scaling.pdf`](figures/fig3_kitaev_fourier_scaling.pdf))
- [PDF](companions/bianchi_cocycles_and_link_abelianization.pdf) · [`companions/bianchi_cocycles_and_link_abelianization.tex`](companions/bianchi_cocycles_and_link_abelianization.tex) — Eisenstein Sczech $1$-cocycles on $\Gamma(2\theta)$ and $\Gamma(2(1+i))$, Gaussian $\mathcal{K}_{-4}$ integrality, and $O(\log\|\gamma\|)$ abelianization of arithmetic link groups $4_1, 5_1^2, 6_2^3$ (Figure [`fig4_bianchi_knot_linking.pdf`](figures/fig4_bianchi_knot_linking.pdf))
- [PDF](companions/secp256k1_oracle_and_deformation_notes.pdf) · [`companions/secp256k1_oracle_and_deformation_notes.tex`](companions/secp256k1_oracle_and_deformation_notes.tex) — Cryptographic interface notes: generic median-of-means Fourier phase-unwrapping oracle reduction, $256$-bit `secp256k1` forward evaluation benchmarks, Picard–Fuchs jet closure, and the open `secp256k1` evaluator frontier

**Historical `v3.0.2` Omnibus Snapshot (preserved untouched):** [`archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf`](archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.pdf) · [`archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.tex`](archive/holomorphic_elliptic_reciprocity_v3.0.2_omnibus.tex)

## One sum distinguishes the markings

**Theorem 1.1** holds for every integer $N\ge 5$. Set $c=\operatorname{lcm}(2,N)-1$ and $F_N(\tau)=\mathcal D_{E_\tau,1/N}(2c+1,c)$. Then

$$
\mathbb C(X_1(N))=\mathbb C(j,F_N)=\mathbb C(X_0(N))(F_N).
$$

For a fixed level and outside a finite set of $j$-values, the sum distinguishes every point of exact order $N$ up to sign on a complex elliptic curve. The points can belong to different cyclic subgroups. Special curves may have collisions.

At $N=9$, two of the three generators up to sign in one subgroup give double poles. Their normalized leading coefficients are $-1/6$ and $1/9$. Section 4.1 derives a seven-case formula that explains why the coefficients distinguish generators at every level. The nonzero coefficient of $q^{-1/N}$ then detects the other coordinate of the marking. The theorem separates all 36 markings up to sign at level nine on a generic curve.

Explicit generators over the $j$-line are known, including [Koo and Shin’s product of Siegel functions](https://doi.org/10.4064/aa141-4-2) for $N\ge6$. Theorem 1.1 identifies a particular generator arising from the same sum that satisfies homogeneous reciprocity.

## Reading guide

- **Sections 1 and 2** introduce the sum, the marked-curve question and the homogeneous reciprocity law.
- **Section 3** fixes the curve $y^2=x^3+1$ and varies the Eisenstein arguments. The main results give integrality, extremality and sharp bounds on the height of congruences associated with large values.
- **Theorem 4.4 and Section 4.1** give the cusp expansions and the proof of Theorem 1.1. Theorem 4.5 expresses the constant at level three in classical Dedekind sums.
- **Section 5 and Appendix A** separate numerical comparisons, exact series computations and formal proofs.

## Verification

### Lean 4.36.0

The [standalone module](lean/Paper2/HolomorphicReciprocity.lean) depends on Mathlib. It contains 65 public theorems, with 47 for the main paper, 10 for the Fourier companion and 8 for the Bianchi companion. The audit checks 508 kernel theorem declarations among 542 module constants.

For Theorem 1.1 the four `x1n_diamond_cusp_` lemmas check coverage, nonvanishing, injectivity and the absolute coefficient comparison for the seven-case table. Section 4.1 proves the analytic and function-field steps. The other formal results include the Weierstrass identities, algebraic inequalities for the Eisenstein estimates and Steps 2–3 of Theorem 4.5 conditional on the identities from Step 1 and the classical Dedekind laws.

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

*(Inside this repository, `lakefile.toml` sets `packagesDir = "../../../../.lake/packages"` to share the Mathlib cache with sibling preprints. If you copy `preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity/` into a standalone archive, simply remove that single `packagesDir` line and run `lake exe cache get && lake build && lake env lean scripts/Audit.lean`.)*

### Standalone Python Verification (Pure Standard Library — Zero Third-Party or Repo Imports)
[`verify_paper02.py`](verify_paper02.py) requires **only Python 3.10+ standard library** (zero `pip` installs, zero imports from `ecdlp_barriers` or any other paper, and enforces assertions enabled) and certifies the core main-manuscript computational claims across 7 stages:
1. the 23-pair complex-analytic Jacobi-theta cross-check (max observed error $8.46 \times 10^{-15}$, checked $< 10^{-13}$);
2. the exhaustive $N(c) \le 2{,}500$ Theorems 3.10 and 3.12 base case ($752$ primary moduli, $875{,}772$ coprime pairs, exact integer radical comparisons with zero floating-point tolerances, both directions of Shell-1 extremizer characterization, exact $6 + 6$ ties on $c = 3 - 2\omega$ and $c = 5 + 2\omega$, $1{,}504$ Shell-2 + $1{,}504$ Shell-3 closed-form checks including the exact mod-$4\theta$ formula for $-4$, non-Shell-1 spectral gap exceptions strictly on Shell 3 at $N \in \{133, 289\}$, exact $M_2(c)$ beat/tie maxima at $N = 1{,}237$ / $1{,}873$ across $22$ beat, $47$ tie-only, and $53$ any-tie moduli) plus the orbit-reduced strict Shell-2 dominance extension on $2{,}500 < N(c) \le 4{,}489$ ($608$ primary moduli, $1{,}981{,}116$ coprime classes, $328{,}658$ $\{\mu_3, k \mapsto 2k^{-1}\}$-orbits outside $\mathcal{S}_1 \cup \mathcal{S}_2$, $0$ beats, $0$ ties);
3. Tables 1–2 ($109{,}638$ Table 1 classes with exact zeros, RMS, $\max/\sqrt{p}$, involution, extremality, and Voronoi inclusion + $2{,}172$ Table 2 exact Eisenstein classes with involution, zeros, norm sums, and both extremizer directions) plus $240$ positive-branch pure-$\mathbb{F}_p$ checks across $n = 31, 79$ and $6$ pairwise non-isomorphic twists $E_b/\mathbb{F}_p$ ($b \in \{2, 3, 5, 7, 13, 17\}$, including anomalous $n = p = 19, 37$) and the separate Remark 3.1 negative-branch check $\mathcal{D}(125, \alpha) \equiv 34 \pmod{43}$ on $E_7/\mathbb{F}_{43}$;
4. Theorem 4.5 (level-$6$ classical Dedekind-sum identity for $\mathcal{I}_3$): $\mathcal{I}_3(a, c) = \mathcal{F}_3(a, c)$ on $792$ odd pairs ($5 \le c < 50$, $\gcd(c, 6) = 1$, $0 < a < 6c$, $\gcd(a, 6c) = 1$), the shifted identity $\mathcal{I}_3(a, c) = \mathcal{F}_3(a + 3c, c)$ on $396$ even pairs ($5 \le c < 50$, $\gcd(c, 6) = 1$, $0 < a < 3c$, $\gcd(a, 3c) = 1$, $2 \mid a$), Case-4 half-slope invariance $\mathcal{I}_3(a + 9r, c + 6r) = \mathcal{I}_3(a, c)$ on all $44$ half-slope pairs ($5 \le c < 50$), and $44$ signed negative-denominator / zero-crossing regression checks;
5. Theorems 1.1 and 4.4. The full run checks all 136 leading exponents and coefficients at levels 5 through 30 directly from the torsion sum (46 regular, 90 polar). It tests separation, the trivial diamond stabilizer, uniqueness of the first index up to phase and the nonzero $Q^{-1}$ coefficient. It also checks the three-term expansions through level 24, level-three sharpness and the level-five example over $\mathbb F_{379}$.
6. Theorem 4.2 and Remark 4.3 extended CM checks (Table 3): numerical cross-check of the proved $k = -1$ closed forms across all odd moduli coprime to $\pi_3$ (up to $\pm 1$, $1 < N(c) \le 120$) on $D = -8$ ($41$ moduli, max err $2.4 \times 10^{-13}$) and $D = -11$ ($56$ moduli, max err $1.9 \times 10^{-13}$), general-$k$ split-$3$ censuses ($1 < N(c) \le 50$, $17$ and $23$ moduli up to $\pm 1$, $390 + 500$ classes, directly verifying both $D = -11$ competing witnesses $k = 2 \mapsto -\tau_{11}$ and $k = 22 \mapsto 4 - 2\tau_{11}$ plus the Remark 4.3(1) Gaussian example $\mathcal{K}_+(-1, 5) = 0, \mathcal{K}_+(\pm i, 5) = \pm 1$), and ramified Galois-trace symbols across all $7$ odd Heegner fields $D \in \{-3, -7, -11, -19, -43, -67, -163\}$;
7. Theorems 3.14 and 3.15 (unified $(a, b)$-quasi-periodicity and general Eisenstein inverse theorem): $238$ representative $(a, b)$ pairs spanning all $6$ unit classes $\epsilon_c \in \mu_6$, both parities, and all $\mathbb{P}^1(\mathbb{F}_3)$ active/inactive classes ($952$ exact shifts, including $30$ non-coprime composite-modulus triples $g = \gcd(a, b, c) > 1$ and the $\mathbb{F}_4$ parity witness $c = -5, A = 7, b = \theta, d = 1, a = 12 - 7\omega$), determinant-telescoping convergent bounds $|b_i|/(C/C_i) \le 2/(1-s)$ and $|e_i|/(C/C_i) \le (1+s)/(1-s)$ across $6{,}438$ prime/composite pairs (max observed ratios $2.816$ and $2.492$), the hyperbolic quadratic-form lower-bound family through $n = 60$ ($Q = 6 - 4\omega$, $N(y_{1,2,3}) = 7, 367, 19{,}081$, $\mathcal{J}_+ = -n\omega^2$, $6 < C_{n+1}/C_n < 9$), exact sharpness $N(\mathcal{J}_+(ab^{-1}, 1-12mt)) = N(\mathcal{J}_+(b(a/2)^{-1}, 1-12mt)) = 12mt^2$ across all $36$ Eisenstein norms $m \le 100$ ($108$ checks) plus exhaustive uniqueness enumeration at $m = 3, t = 1, c = -35$ ($6$ unit multiples of $(2, \theta)$, $H = 12 > 1225/108$ at $\delta = 6/35$), strict discrete shell locking at $\delta = 1/10$ on $N(c) = 14{,}503$ ($48/48$ classes in $N^* \in \{1, 3, 4, 7\}$, plus all $72$ classes at $\delta = 1/12$ inside $N^* \le 13$), and $5/5$ composite non-coprime classes at $g = 2 - \omega$ ($N^* = 49$).
*(Supplementary empirical companion items—the archived $21{,}912$-label Gaussian height summary, the Figure 2(a) untranslated cross-trace benchmark curve, and the archived Table 2 complex-analytic floating-point distance column—reside in the shared repository result archives in `python/results/` and plotting script `python/scripts/generate_paper2_figures.py`.)*

```bash
# Full standalone certification (~130s, machine-dependent, strict isolated Python mode)
python3 -I verify_paper02.py

# Fast smoke test (~3.3s)
python3 -I verify_paper02.py --quick
```

### Shared Repository Companion Scripts & Figure Regeneration
```bash
cd ../../../python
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
  title        = {Elliptic Reciprocity Symbols, Modular Curve Generators and Eisenstein Extremality},
  year         = {2026},
  howpublished = {\url{https://github.com/ro-ai-labs/math/tree/main/preprints/automorphic-cohomology/02-holomorphic-elliptic-reciprocity}}
}
```
