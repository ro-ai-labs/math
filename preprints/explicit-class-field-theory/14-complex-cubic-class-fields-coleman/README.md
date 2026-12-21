# Paper 14 — Phase-Free Reconstruction, Elliptic Gamma Products, and Norm-Compatible Units over Noncyclotomic Complex Cubic Fields

**Author:** Mihai Cvasnievschi  
*AI-assistance disclosure:* Gemini 4 Neon and OpenAI GPT Astra 6.3 assisted with symbolic and numerical computations, Lean formalization, verification scripts, and manuscript drafting; the author takes full responsibility for all proofs, computations, and claims.

This directory is a self-contained source package (zero source-level dependencies on any other paper in this repository) for explicit class field theory over noncyclotomic complex cubic fields ($r_1 = 1, r_2 = 1$). The base-layer ($R = 1$) complex elliptic gamma evaluation and reciprocity proof for $D = -31$, $\mathfrak{q} = (11, \theta - 9)$ has been audited and promoted to the standalone manuscript **[Paper 23](../23-elliptic-gamma-units-discriminant-31/README.md)**.

## Paper 14 Contents

- `complex_cubic_class_fields_coleman.tex` / `.pdf` — Revised manuscript (`Mihai Cvasnievschi`, with self-contained proof of Theorem 3.3, conditional Corollary 3.6 resting on Paper 23, and Appendix A reproducibility details).
- `requirements.txt` — Pinned Python dependency (`python-flint==0.9.0`, Python 3.10+).
- `src/` — Standalone verification suite:
  - `hecke_lfun_engine.py` — Numerical inverse-Mellin approximate functional equation engine using Miller's backward ODE table (`x f''' + f'' + 2f = 0`) and class-number-1 complex cubic Dirichlet coefficient builder.
  - `verify_deg162_and_coleman41.py` — Exact two-prime group-ring Bézout identity mod $X^{27}-1$, degree-162 decompression (`SHA-256`), Pell identity, exact $V_3 \sigma^9(V_3)\sigma^{18}(V_3) = V_2$ and $N_{H_3/H_2}(A_3) = A_2$, unconditional degree-162 certificate mod `9397`, and exact 41-term Coleman interpolation over $\mathbb{Z}_3[i][y]$ (checking valuation thresholds at mod $3, 9, 27, 81$ and residuals mod $3^{36}$).
  - `verify_bcg_elliptic_gamma.py` — Direct 180-digit FLINT ball-arithmetic Bergeron–Charollois–García (BCG) elliptic gamma evaluation (retaining interval radii and explicit rigorous Fourier tail bounds) for $\mathfrak{a}_{13}, \mathfrak{a}_{17}$ across $R \in \{1, 9, 27, 81\}$ (degrees 6, 18, 54, 162), two-prime unsmoothed complex-phase verification ($\le 1.03\times 10^{-152}$ at $R=81$ on fresh runs), independent degree-162 reconstruction from pure real BCG logarithms without accessing the reference coefficient table or invoking its decompressor, and Miller-ODE cross-check of 9 primitive conductor-81 Hecke $L'(0, \chi\psi_{27}^k)$ twists (mod conjugation, with independent $t = 0.97$ third split).
  - `verify_inert3_and_twists.py` — Numerical base $L'(0)$ checks (with $t = 0.97$ third split) for $D = -23$ ($\mathfrak{q}_{19}, \mathfrak{q}_{43}, \mathfrak{q}_{59}$) and $D = -44$ ($\mathfrak{q}_{43}$), exact $\log_3 v \in \mathbb{Q}_{27}$ at $\mathfrak{q}_{59}$, local Coleman integrality and Frobenius augmentation $(2+\beta+\beta^2)d' \bmod 3$ at $D = -23, \mathfrak{q}_{19}$, and numerical character tests for the four real quadratic twists $D' \in \{5, 8, 12, 13\}$ over $D = -31$.
  - `verify_supplement.py` — Exact lower-layer Pell, norm, and split-prime generation certificates ($m = 3, 9$ for $D = -31$ mod `4447`, `8101` and $D = -23$ mod `15733`, `17443`), cosine-basis height reduction check ($65 \to 16$ digits), Artin shift and $R = 243$ Bézout check, all-layers coprimality and explicit $R = 243$ split-prime witness $q_4 = 30133$, exact $D = -23$ ($\mathfrak{q}_{19}, \mathfrak{q}_{43}$) unit checks, and (under `--full`) 660-bit signed Fourier comparisons for $D = -23, \mathfrak{q}_{19}$ through $R = 27$ ($\le 7.60 \times 10^{-203}$).
  - `verify_paper14.py` — Master Python verification harness (`--fast` / default, and `--full`).
  - `verify_hecke_pari.gp` — Independent native PARI/GP (`2.13.3`) cross-check of base/tower class numbers, algebraic decompression/Pell/norm checks, and all 14 Hecke $L$-derivatives ($R=1,9,27,81$, 39 conjugates) to $\le 1.49 \times 10^{-54}$.
  - `cuda_bcg_verify.cu` — Standalone C++/CUDA (`sm_89`) double-double ($\sim 31$-digit) verifier independently recomputing all 4 BCG complex-phase layers ($R \in \{1,9,27,81\}$, $3{,}149{,}280$ factors at $R=81$) to $\le 7.45 \times 10^{-25}$ on an RTX 4090 with zero shared Python/FLINT code.
- `lean/` — Standalone Lean 4.36.0 + Mathlib package (`Paper14`, 8 modules checking finite computational certificates and abstract algebraic/cohomological lemmas; no main theorem of the paper is formalized as stated). Note: `lakefile.toml` points `packagesDir` to the repository's shared pinned Mathlib checkout (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) for offline builds.
- `results/` — Machine-generated 180-digit interval verification outputs (`bcg_deg162_summary.json`, `bcg_R81_logs.json`). Replaying the serialized `R=81` interval cache via `--reuse-R81-logs` yields a slightly wider maximum relative enclosure (`<= 1.874e-152`) due to outward interval serialization; Table 1 (`<= 1.03e-152`) comes from the fresh in-memory run before serialization.

## Reproducing Paper 14 Checks

```bash
# Fast Python verification (~14s): exact degree-162/lower-layer algebra, split-prime certificates,
# 41-term Coleman interpolation, 180-digit interval BCG complex phases through R=27 (deg 54),
# inert-at-3 base L-values & local Coleman integrality, and four quadratic twists:
python3 -B preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/verify_paper14.py --fast

# Full Python verification (~5m on 15 cores): adds 660-bit D=-23 signed Fourier checks through R=27,
# fresh recomputation of all 3,149,280 180-digit interval R=81 BCG factors, independent
# degree-162 reconstruction, and numerical conductor-81 Miller-ODE Hecke L-derivative cross-checks:
python3 -B preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/verify_paper14.py --full

# Independent native PARI/GP 2.13.3 Hecke L-derivative cross-check (~88s, deg 6..162):
gp -fq -s 512M preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/verify_hecke_pari.gp

# Independent RTX 4090 CUDA double-double BCG verifier (~2.9s across R=1,9,27,81):
nvcc -O3 -arch=sm_89 preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/src/cuda_bcg_verify.cu -o /tmp/cuda_bcg_verify && /tmp/cuda_bcg_verify

# Lean 4 kernel build and local axiom + signature-stability audit:
lake --dir preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/lean build
lake --dir preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/lean env lean \
  preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/lean/scripts/Audit.lean
```

Verbatim output of `Audit.lean` (pinned Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero `sorry`, zero `native_decide`):

```text
AUDIT PASS: 65/65 explicit named theorems verified (20 typed signature guards).
140 namespace theorem declarations and 310 imported Paper14 declarations checked.
No axioms outside [propext, Classical.choice, Quot.sound].
```

---

## Companion Research Drafts

The `companions/` directory contains 73 companion research drafts extending these methods across higher periods and related moduli (the discriminant `-31` base evaluation draft `cubic_gamma_value.tex` has also been audited and issued as standalone [Paper 23](../23-elliptic-gamma-units-discriminant-31/README.md)).

## How many factors does a reciprocal unit orbit need?

[The length of a reciprocal unit orbit in a cyclic extension](companions/reciprocal_orbit_length.pdf) · [LaTeX source](companions/reciprocal_orbit_length.tex) · [Exact checks](companions/check_orbit_length.py)

Let $L/K$ be cyclic of even degree $n$ and tame at every finite prime. Let $j$ be the involution and let $W$ be a unit satisfying $jW=W^{-1}$ and $\mathcal O_K[gW:g\in G]=\mathcal O_L$. Write $N_d$ for the $\mathcal O_K$-span of products of at most $d$ conjugates, including $1$.

**Sharp range.** Write $n=2^h m$ with $m$ odd. The worst-case length $D(n)$ is the maximum over all such extensions and units, allowing the base to vary. [Theorem 1](companions/reciprocal_orbit_length.pdf) gives $D(n)=(m-1)/2$ when $m\ge\max(7,4h+1)$. The examples can be unramified at every finite prime, with $j$ complex conjugation at a real place of the base.

For all $h\ge1$ put $L_0=\lfloor\log_2 m\rfloor$. Theorem 1 and [Theorem 18](companions/reciprocal_orbit_length.pdf#page=14) together give

$$
D(2^h m)\le\max\left\{(m-1)/2,\ h+\min\left(\max\{L_0,\lceil(m-1)/4\rceil\},2L_0\right)\right\}.
$$

For $h\ge2$ we also have $D(2^h m)\le\max\{(m-1)/2,2h\}$. Another sufficient condition for the sharp formula is $m\ge2h+4\lfloor\log_2 h\rfloor+9$. The smallest threshold remains open.

**Why four factors suffice in degree 36.** [Section 6](companions/reciprocal_orbit_length.pdf#page=11) proves $D(36)=4$ without enumerating supports. The key input is a bound for finite-dimensional standard graded algebras with pairs of linear forms whose products vanish and have no common projective zero. [Theorems 5 and 6](companions/reciprocal_orbit_length.pdf#page=3) give the Kruskal–Katona inequalities and a sharp gap. A Gorenstein algebra in this class with socle degree $d\ge2$ and more than $d$ generators in degree one has dimension at least $5\cdot2^{d-2}$. At $d=5$ this is $40$, too large for a quotient of dimension at most $36$.

**Powers of two.** [Theorem 2](companions/reciprocal_orbit_length.pdf) gives $\min\{d\ge1:2^h+d<2\cdot3^d\}\le D(2^h)\le h$, with upper bound $h-1$ for $h\ge4$. In particular $D(16)=3$. The [ramified construction](companions/reciprocal_orbit_length.pdf#page=19) has exact local rank in degree $d\ge1$ equal to the count of $0\le i<2^h$ with ternary digit sum $s_3(i+d)\le2d$. Its local length gives the lower bound for the global maximum.

**Ramified fibres.** [Theorems 23 and 24](companions/reciprocal_orbit_length.pdf#page=23) realize the allowed truncated reciprocal series over number fields for a single component of even inertia order and two components of odd inertia order. For odd $e$, [Corollary 25](companions/reciprocal_orbit_length.pdf#page=26) gives the worst **local** length at inertia order $e$ in degree $2e$ as $\log_2 e-\log_2\log_2 e+O(1)$. The global maximum is $(e-1)/2$ for $e\ge7$.

In degree twelve with wild ramification, four factors always suffice. An infinite family has $[\mathcal O_L:N_3]=9^4$ and $\mathcal O_L=N_3+\mathcal O_K W^4$.

[Theorem 26](companions/reciprocal_orbit_length.pdf#page=27) extends the local calculation below to **every** residue field for tame inertia of order three in degree twelve. There are two types of quadratic defect. In either case $(\sigma W)^2/W$ fills the missing residue line for the generator $\sigma$ in the theorem.

These are draft proofs over the base integers, independent of the Stark unit identifications and hypothesis (L). The following section treats the separate question of generation over $\mathbb Z$. The exact checks use only the Python standard library. Run them from `companions`.

```bash
python3 -BO check_orbit_length.py
python3 -BO check_orbit_length.py --m 9 15 21 --four 65 67 --family 5 321 --ternary 1 20 --binary 15
```

Use `--m` and `--four` for odd parameters in degrees $2m$ and $4m$. The repeatable `--family H M` option constructs the fibre at degree $2^h m$ for $h\ge2$ and odd $m\ge3$. Use `--ternary FIRST LAST` to compare the series expansion and every product support with the digit formula through saturation for an inclusive range of exponents. Use `--binary D` to check the first gap and every exponent up to the last gap through product degree $D$. The default run independently checks the degree-36 result by enumerating Fourier supports for a single orbit in characteristic prime to 36. The program computes span dimensions by separating the two frequencies, compares them with direct elimination in smaller cases, checks both local corrections modulo $p^2$, and tests all 64 sign words above three in the wild family. The existence of number fields in the second tame family uses Hilbert irreducibility. The script checks the prescribed reductions.

## How many factors of a Stark unit do we need?

[Quadratic products and one cubic term in the orbits of Stark units](companions/stark_orbit_span.pdf) · [LaTeX source](companions/stark_orbit_span.tex)

One formula works at the 28 ray moduli in [Table 1](companions/stark_orbit_span.pdf#page=2) over the cubic fields of discriminants $-23$ and $-31$. Take the Stark unit $W$ and let $M_2$ be the integer span of $1$, its conjugates and all pairwise products. The order $D$ generated by the conjugates satisfies

$$D=M_2+\mathbb Z\,\frac{(\sigma_2 W)^2}{W}.$$

Here $\sigma_2$ is arithmetic Artin at $(2)$. Inversion is a conjugate, so the last term has degree three. [Theorem 1](companions/stark_orbit_span.pdf#page=1) also reduces the quadratic products to translates of $W\sigma_a(W)$ for signed divisors $a$ of six, where negative residues use positive lifts.

* Quadratic products suffice at 21 moduli. The seven remaining quotients are infinite cyclic at norms 11, 19, 35 and 95, cyclic of order four at 61 and 109, and cyclic of order seven at 763. [The trace congruences](companions/stark_orbit_span.pdf#page=8) explain why reversing the action fails at 61 and 109.
* [Propositions 2–3](companions/stark_orbit_span.pdf#page=4) give an integral spanning test and an exact index formula for tame abelian extensions with the stated residue conditions. At norms 61 and 109 the separate character indices multiply to 16. The integral index is four.
* [Propositions 5–6](companions/stark_orbit_span.pdf#page=9) determine the quotient after tracing to every intermediate field. The order is maximal at 22 moduli. One additional orbit recovers all missing residues at each of the other six.

[Theorem 7](companions/stark_orbit_span.pdf#page=10) classifies the quadratic obstruction in local cyclic extensions of degree 12 with inertia of order three and residue field size $q\equiv7\pmod{12}$, including products of completions. Whenever an orbit with $s^2W=W^{-1}$ for an order-four generator $s$ generates the integer algebra, the same cubic completes its quadratic span. Two trace tests explain the missing character at norm 763. Both possible exceptions occur in examples at infinitely many primes. This local result uses no numerical tables.

The eight period-six applications retain the [external logarithm hypothesis (L)](https://math.mit.edu/~drew/schanuel/#complexlogarithms). The other 20 and the general criteria are independent of (L). The draft uses the unit and Artin identifications from the earlier companions. It awaits independent review. The computations are outside Lean.

The [ray coordinates](companions/stark_orbits.py), [character indices](companions/stark_index.py) and [span verifier](companions/verify_stark_spans.py) derive the groups and quotients from the period and unit formulas. The norm-11 proof is algebraic. After the earlier unit checks, run these commands from `companions` with Python 3.11, python-flint 0.9.0, NumPy 1.26.4 and SciPy 1.13.1.

```bash
python3 -BO test_stark_spans.py
python3 -BOu verify_stark_spans.py --periods 1 2 3 4 5 --jobs 2
python3 -BOu verify_stark_spans.py --periods 6 --jobs 2
```

## Which integers do elliptic gamma units generate?

[Orders generated by elliptic gamma units in cubic ray class fields](companions/period_six_orders.pdf) · [LaTeX source](companions/period_six_orders.tex)

[Theorem 1](companions/period_six_orders.pdf#page=1) gives a single formula for the eight period-six fields. Let $v$ be the canonical unit and $j$ the involution at the real place. The orbit of $v^2$, the orbit of $v$ and all the smoothings generate the same algebra over the cubic integers. It consists of the integers reducing to a common scalar above every finite prime whose inertia contains $j$.

* In four fields, including the field of relative degree 58,320, this is the full ring of integers. In the other four the indices are $19^4$, $19^{29}$, $109^4$ and $109^{29}$. [Corollaries 6–7](companions/period_six_orders.pdf#page=7) recover the missing residues with a formula involving two conjugates, and give additive generators in every intermediate field by relative traces.
* [Proposition 8](companions/period_six_orders.pdf#page=8) tests which powers preserve the order. The field generation and normality statements in the preceding draft hold for every nonzero power. Integral generation can fail for infinitely many of them.
* [Lemma 2](companions/period_six_orders.pdf#page=3) computes the index and conductor using tame inertia weights. [Theorem 9](companions/period_six_orders.pdf#page=9) gives a polynomial for any set of moment conditions at an odd prime. Both formulas are implemented in [a standalone Python module](companions/tame_orders.py). [Theorems 11–12](companions/period_six_orders.pdf#page=10) identify the exact multiplier ideal $(19,\beta-6)$ in the mixed and pure reconstructions.

The field applications depend on the descent argument below and its [external logarithm theorem (L)](https://math.mit.edu/~drew/schanuel/#complexlogarithms). They await independent review. The general local formulas are independent of (L). The checks use exact arithmetic and rigorous complex enclosures outside Lean.

After the period-six descent checks, run the following in `companions`. The replay reconstructs the enclosures from the series.

```bash
python3 -BO test_orders6.py
python3 -BOu verify_orders6.py --jobs 8
```

## Reciprocity for the smoothed values and bases over every intermediate field

[Elliptic gamma reciprocity and completely normal units in eight cubic ray class fields](companions/period_six_descent.pdf) · [LaTeX source](companions/period_six_descent.tex)

[Theorem 1](companions/period_six_descent.pdf#page=1) proposes a proof of the unit and Artin reciprocity assertions of [Bergeron, Charollois and García](https://arxiv.org/abs/2311.04110) for the eight additional period-six moduli over the cubic field of discriminant $-23$. It applies to every allowed auxiliary prime and every class. Every nonzero integral power of each smoothed value generates the indicated field over $\mathbb Q$. Over every intermediate field containing the cubic base its conjugates form a vector space basis.

This fourth draft uses the three earlier period-six arguments below, including the [external logarithm theorem (L)](https://math.mit.edu/~drew/schanuel/#complexlogarithms). Its deductions are outside Lean and await external review. The case of general cubic fields and moduli remains open here.

* [Lemma 2](companions/period_six_descent.pdf#page=2) gives an inequality for certifying exact polynomial identities over extensions of a cubic field with one real place. [Sections 2–3](companions/period_six_descent.pdf#page=3) use integer phase corrections and correlations of known units to descend the canonical nineteenth roots.
* [Sections 4–5](companions/period_six_descent.pdf#page=7) identify the pure values simultaneously by a logarithmic correction on each cycle. Using the first, third and fifth powers reduces the highest degree needed for the final identity to four.
* [Proposition 9](companions/period_six_descent.pdf#page=12) bounds the auxiliary primes that require individual normality tests in any finite abelian extension. Here the bound leaves 61 prime ideals and 50 finite Fourier transforms.
* [Theorem 10](companions/period_six_descent.pdf#page=13) gives the unit indices in terms of the relative class number. At the three mixed levels needed for full rank, the quotient of the group generated by the canonical units $\theta$ by all their smoothings is $(\mathbb Z/2)^3$.

After the three earlier period-six checks, run the following in `companions`. The script starts from the series. Use `--jobs 1` for a single worker.

```bash
python3 -BO test_descent6.py
python3 -BOu verify_descent6.py --jobs 8
```

## Eight ray fields and a formula for the unit index

[Elliptic gamma units from character determinants and Frobenius on proper divisors](companions/period_six_reciprocity.pdf) · [LaTeX source](companions/period_six_reciprocity.tex)

[Theorem 1](companions/period_six_reciprocity.pdf#page=1) gives generators for eight ray fields of degrees 12 through 58,320. The proof uses the earlier algebraicity and permutation results and the [external logarithm theorem (L)](https://math.mit.edu/~drew/schanuel/#complexlogarithms). We have not replayed the external proof. This draft awaits external review.

* [Lemma 5](companions/period_six_reciprocity.pdf#page=5) gives a descent criterion for algebraic numbers from their absolute values over complex cubic fields. [Theorem 6](companions/period_six_reciprocity.pdf#page=7) determines the action on the largest field by Frobenius tests on proper divisors.
* [Corollary 8](companions/period_six_reciprocity.pdf#page=9) gives sufficient powers for field generation and reciprocity for every allowed smoothing. The draft proves integrality for the values themselves. The [fourth draft](companions/period_six_descent.pdf) above addresses the remaining descent.
* [Section 5](companions/period_six_reciprocity.pdf#page=10) counts supported characters for squarefree moduli by inclusion and exclusion. The top field alone gives rank 29,142. Two proper levels supply the missing nine directions each, and both are necessary.
* [Theorem 12](companions/period_six_reciprocity.pdf#page=12) identifies the exponent tables satisfying moment conditions over any prime field with a lattice of finite differences. Two explicit products suffice under dilation at 19. [Corollary 14](companions/period_six_reciprocity.pdf#page=15) gives the resulting unit index in terms of the relative class number.

After the two earlier period-six checks below, run the following in `companions`.

```bash
python3 -BO character_counts6.py
python3 -BO orient6.py
```

These scripts check the arithmetic and the enclosures. The deductions in the manuscript are outside Lean.

## Galois conjugates from trace differences

[Recovering Galois conjugates of elliptic gamma ratios from trace differences](companions/period_six_permutations.pdf) · [LaTeX source](companions/period_six_permutations.tex)

This follow-up to the interpolation proof below asks whether the conjugates of an isolated solution are among the analytic rows.

* [Theorems 1 and 10](companions/period_six_permutations.pdf#page=1) give a permutation of all 34,443 long rows for the nineteenth powers of the ratios and for all balanced monomials. The other embedding of the sextic coefficient field over the cubic base adds inversion. The proof uses commuting operators to recover 41 missing dimensions and a tensor with second moments $1,1,-2$ to separate rows.
* [Theorem 9](companions/period_six_permutations.pdf#page=8) gives the criterion for primes $p\ge 5$. [Appendix A](companions/period_six_permutations.pdf#page=20) counts balanced tables for every odd prime. With 19 labels and a trace mass bound of $2n-1$, the specified two-filter calculation cannot meet its rank conditions at periods $n\ge10$ prime to 19. The corresponding interpolation test with two mass bounds fails for $n\ge11$.
* [Theorem 15](companions/period_six_permutations.pdf#page=11) identifies the Artin action at the product of the primes of norms 7 and 109. The pure smoothing at 19 and the mixed nineteenth powers generate the predicted fields of degrees 12 and 216. For arbitrary allowed smoothings, the field and reciprocity results apply to the powers in Corollary 17. [Sections 4.4–4.5](companions/period_six_permutations.pdf#page=15) give the ranks and Smith factors without requiring integrality.
* [Section 4.6](companions/period_six_permutations.pdf#page=19) deduces integrality at these two levels using the external logarithm theorem specified there. The later [descent argument](companions/period_six_descent.pdf) addresses the unpowered smoothings. This draft awaits external review. Its own proofs are outside Lean.

After the period-six commands below, run the following in `companions` with the same dependencies.

```bash
python3 -IBO count_patterns.py --fixed --period 6 7 10 --obstruction
python3 -BO verify_perm6.py
```

## Period six and interpolation on affine orbits

[Algebraicity of elliptic gamma values by interpolation on affine orbits](companions/period_six_algebraicity.pdf) · [LaTeX source](companions/period_six_algebraicity.tex)

[Theorem 1](companions/period_six_algebraicity.pdf#page=1) proposes a proof of algebraicity for all the allowed smoothings at the twelve divisors of $(\beta^{54}-1)$ where the real place becomes complex. Four of the moduli occur in the period-two and period-three results. The eight further moduli account for **72,678 ray classes**. The prime over 271 at period six has $\beta=145$ in the residue field, so the modulus of norm 5,149 differs from the one at period five.

* [Theorem 3](companions/period_six_algebraicity.pdf#page=2) gives an interpolation criterion for any odd prime field. If the two test families have masses at most $a,b$ and the rank hypotheses hold, the coordinates of a block of size $h$ generate an extension of degree at most $(4b)^h$ over the field of the differences.
* [Sections 2–3](companions/period_six_algebraicity.pdf#page=3) pair translation-invariant sums with differences. Two matrices of order 1,931 give equations for 34,443 rows in groups of nine or eighteen. The verifier checks the analytic inputs by ball arithmetic and certifies both inverses and all 1,931 local ranks by integer inequalities. [Corollary 7](companions/period_six_algebraicity.pdf#page=8) gives algebraic trace differences through mass thirteen at every period prime to nineteen.
* [Section 4](companions/period_six_algebraicity.pdf#page=8) gives a common field bound for all auxiliary primes. Distribution to the modulus of norm 109 saves a factor of 181 in the bound. The [character](companions/period_six_reciprocity.pdf) and [descent](companions/period_six_descent.pdf) arguments above address the field, integrality and reciprocity questions.
* [Section 5](companions/period_six_algebraicity.pdf#page=13) counts rows and blocks at every period by determinants and divisor inversion. It gives the number of boundary points from the Smith factors and proves that a fixed label prime eventually requires tests of exponentially growing mass. The counts apply to the noncyclic groups at periods seven and eight. The analytic calculation here covers period six.

The proof relies on the earlier companions and awaits external review. It is outside Lean. From this directory use Python 3.11, python-flint 0.9.0, NumPy 1.26.4, SciPy 1.13.1 and GNU C++20 with OpenMP and 128-bit integers.

```bash
cd companions
python3 -IBO formula_orbit.py 3 4 5 6 7 8 19
python3 -IBO verify_transfer6.py
python3 -BO verify_affine6.py
```

The computation starts from the defining series and needs no GPU or precomputed tables.

## Period five and a rank bound for every period

[Elliptic gamma units from short Fourier products in a cubic ray field of relative degree 6480](companions/period_five_units.pdf) · [LaTeX source](companions/period_five_units.tex)

[Theorem 1](companions/period_five_units.pdf#page=1) proposes a proof of the Bergeron–Charollois–García unit and reciprocity conjecture for all seven nontrivial divisors of $(\beta^{45}-1)$ in the cubic field of discriminant $-23$. The modulus of norm 19 occurs in earlier work. The six other moduli account for 6,982 ray classes. Together with period four this covers all 17 moduli in the higher trace calculation below.

* [Sections 2–5](companions/period_five_units.pdf#page=3) reconstruct the values from Fourier products with at most six factors. Two Gram matrices remove possible denominators. Three Frobenius elements generate the predicted group of order 6,480. The analytic identification uses 3,306 trace differences.
* [Sections 6–8](companions/period_five_units.pdf#page=11) recover the pure units using a normal basis. At the six new levels, conjugates of every nonzero power of each smoothed value give a basis over every intermediate field. One unsmoothed lift at norm 5,149 misses a quadratic character, with span of dimension 107 out of 108.
* [Theorem 13](companions/period_five_units.pdf#page=19) gives Stark rank 3,230 at the largest modulus and 3,240 across the seven levels. Three levels suffice for full rank and five are needed to generate the Stark subgroup. The two auxiliary ideals of norms 7 and 97 specified there suffice to generate all smoothed values. The unit index formulas retain the class number ratio.
* [Section 10](companions/period_five_units.pdf#page=21) bounds the rank of the matrix of translates of partial zeta derivatives. For every complex cubic field, the rank of the corresponding logarithm matrix approaches the full odd rank along growing unit periods. [Theorem 17](companions/period_five_units.pdf#page=24) proves pairwise distinct translates at every full period $(\beta^{9m}-1)$ here. This last result does not assume algebraicity. [Corollary 18](companions/period_five_units.pdf#page=26) extends the separation to ratios for every $m\ge 3$.
* [Section 11](companions/period_five_units.pdf#page=26) combines the gamma values into one product whose logarithms recover the primitive odd derivatives up to a common multiplier and smoothing. The logarithm formula applies to abelian extensions of any complex cubic field in which the real place becomes complex. The field generators and unit indices in Theorem 20 require unit reciprocity at the contributing levels. At period five, [Proposition 21 and Corollary 22](companions/period_five_units.pdf#page=28) give a product of three values with full relative unit rank. Taking norms gives generators for 532 intermediate fields. Quadratic traces then give generators for the other 224, counting the two endpoints. No two levels suffice for this norm construction. [Theorem 23](companions/period_five_units.pdf#page=30) gives the least multipliers for exact recovery, 3,240 for Stark units and 1,620 for smoothed units.

The research draft depends on the earlier companions. Its mathematical proofs await external review and are outside Lean. From this directory use Python 3.11 and python-flint 0.9.0 to run

~~~bash
python3 -BO companions/verify_period5.py
python3 -BO companions/stark_index5.py
python3 -IBO companions/verify_period_ranks.py
python3 -BO companions/primitive5.py
~~~

The first command evaluates the gamma values once at 768 bits and reuses the enclosures for each stage, including the complete normality tests. The other three check the unit indices, the finite estimates for the rank bound, the subgroup counts and the projections used to prove minimality. The differential and trace checks appear under **Algebraicity at periods four and five** below.

## Elliptic gamma units at period four

[Elliptic gamma units in a cubic ray field of relative degree 432](companions/period_four_units.pdf) · [LaTeX source](companions/period_four_units.tex)

For the cubic field of discriminant $-23$, [Theorem 1](companions/period_four_units.pdf#page=1) proposes a proof of the Bergeron–Charollois–García unit and reciprocity conjecture at eleven finite moduli. These are all the divisors of $(\beta^{36}-1)$ with totally complex narrow ray field, where $\beta^3=\beta+1$. The norms 19 and 133 overlap the sextic calculation. The nine additional moduli account for 676 ray classes.

* [Sections 3–5](companions/period_four_units.pdf#page=5) recover the units from products of two and three Fourier coefficients. Two Frobenius calculations give all 432 automorphisms. Integral traces and a certified inverse Jacobian identify the units with the analytic values.
* [Sections 6–7](companions/period_four_units.pdf#page=11) treat the divisors without the prime over 19, including the cube root at norm 35. Every nonzero integer power of an individual smoothed value generates the corresponding field. At norm 24,605 the degrees over $\mathbb Q$ are 1,296 for the value and 559,872 for its squared absolute value.
* [Theorems 9 and 10](companions/period_four_units.pdf#page=18) give rank 209 for the Stark units of the largest modulus alone and 216 across all eleven. They compute unit indices in terms of a class number ratio. The two auxiliary ideals of norms 17 and 101 specified there generate the entire subgroup of smoothed values as the classes and moduli vary. One auxiliary prime cannot suffice.

This is a research draft. The proofs use the earlier companions below and await external review. They are outside Lean. The finite checks use Python 3.11 and python-flint 0.9.0. From this directory run

~~~bash
python3 -IBO companions/phase45.py 4
python3 -IBO companions/phase45.py 5
python3 -BO companions/resolvents4.py
python3 -BO companions/inertia4.py
python3 -BO companions/pure4.py
python3 -BO companions/stark_index4.py
~~~

The first two runs print the phase corrections, including those for period five. The next three use [units4.py](companions/units4.py) for analytic inputs and candidate reconstruction. The last uses exact arithmetic for ranks, lattice indices and the two-prime test. The differential and trace checks are in the next section.

## Algebraicity at periods four and five

[Algebraicity of elliptic gamma values at seventeen cubic ray moduli](companions/higher_gamma_traces.pdf) · [LaTeX source](companions/higher_gamma_traces.tex)

For the complex cubic field of discriminant $-23$, [Theorem 1](companions/higher_gamma_traces.pdf#page=1) gives a proposed proof of algebraicity of the Bergeron–Charollois–García values for all allowed auxiliary primes at [17 finite moduli](companions/higher_gamma_traces.pdf#page=12). The 7,666 narrow ray classes count each class with its modulus. The moduli of norms 19 and 133 already occur in the sextic unit calculation below.

* [Theorems 2 and 5](companions/higher_gamma_traces.pdf#page=2) allow two different lists of shifts. Equal first and second moments modulo 19 lead to integral trace differences through rank seven.
* [Lemma 7 and Theorem 8](companions/higher_gamma_traces.pdf#page=10) use 6,678 pairs of six-element sets. They certify nonsingular systems of 322 and 3,306 equations at periods four and five. A simple isolated solution gives algebraicity without identifying its minimal polynomial.
* [Proposition 10 and Theorem 11](companions/higher_gamma_traces.pdf#page=13) give explicit powers in a common number field and remove the auxiliary prime. [Proposition 12](companions/higher_gamma_traces.pdf#page=14) gives distribution relations for the complex values themselves.

The period-four and period-five companions above propose proofs of the unit property, membership in the predicted ray fields and Artin action for all 17 moduli. The draft uses the earlier contour and gamma unit proofs below. Those arguments and the deductions here await external review and are outside Lean.

From this directory with Python 3.11, python-flint 0.9.0, NumPy, SciPy and g++ with OpenMP run

~~~bash
python3 -IBO companions/verify_many_residues.py
python3 -IBO companions/verify_transfer45.py
python3 -BO companions/orbit45.py
python3 -BO companions/verify_rank_six.py
~~~

[Section 7](companions/higher_gamma_traces.pdf#page=15) describes additional checks by [direct series](companions/verify_many_traces.py), [differentiation in complex balls](companions/audit_rank_six.py) and [full integer products in FLINT](companions/audit_rank_six_inverse.py). The [C++ verifier](companions/rank_six.cpp) checks the floating-point inverse proposal by exact integer arithmetic.

### Optional CUDA comparison for both Jacobians

The default command and CI use the CPU. With an NVIDIA GPU, `nvcc` and cuBLAS, the same verifier can run the exact residual calculation on the GPU. Use `compare` to check every integer row sum against the CPU using the same proposed inverse. Use `cuda` to compute those sums only on the GPU. Both modes keep the ball enclosures, proposal and final norm inequality on the CPU. The GPU path was tested on an RTX 4090 with CUDA 12.6 and compiles for `sm_80`.

~~~bash
python3 -BO companions/verify_rank_six.py --backend compare
python3 -BO companions/verify_rank_six.py --backend cuda
~~~

[The CUDA code](companions/rank_six_cuda.cu) splits the signed integer real and imaginary parts into six-bit digits on the left and five-bit digits on the right. Each integer matrix product has at most $2n$ nonzero terms per entry. Even the sum of absolute values is at most $2\cdot3306\cdot63\cdot31=12{,}913{,}236<2^{24}$. The kernel recombines the products in signed 128-bit arithmetic before subtracting the scaled identity and summing absolute values. The proof bounds and input checks are the same in all three modes. A failed GPU check stops the requested run.

## Individual elliptic gamma units at period three

[Elliptic gamma units in a ray class field of degree seventy-two](companions/period_three_units.pdf) · [LaTeX source](companions/period_three_units.tex) · [Polynomial data](companions/period_three_field.json)

For $\beta^3=\beta+1$ and $\Im\beta<0$, let $K=\mathbb Q(\beta)$, $\mathfrak q=(19,\beta-6)$ and $\mathfrak r=(109,\beta-26)$. [Theorem 1](companions/period_three_units.pdf#page=1) gives a proposed proof of the [Bergeron–Charollois–García conjecture](https://arxiv.org/pdf/2311.04110#page=11) for $\mathfrak r$ and $\mathfrak q\mathfrak r$ for every allowed auxiliary prime and every ray class. The smoothed values generate fields of degrees 4 and 72 over $K$, or 12 and 216 over $\mathbb Q$.

* [Theorem 5](companions/period_three_units.pdf#page=9) recovers the 36 individual normalized ratios from the cyclic trace below. Four triples of shifts give 36 equations. An algebraic norm bound proves that the candidate tuple satisfies them exactly. An interval Jacobian then gives uniqueness in a box containing both tuples.
* [Sections 5 and 6](companions/period_three_units.pdf#page=11) resolve the sign at norm 109, give the two Stark units and their norms, and determine the minimum number of auxiliary primes that generate the smoothing group with signs. Two suffice at norm 109 and three at norm 2,071.
* [Proposition 9](companions/period_three_units.pdf#page=17) explains why this system alone cannot isolate individual ratios at higher prime periods coprime to 19. At period five there are 3,306 variables and at most 60 independent equations.

These are research drafts awaiting external review. The computations check the finite parts of the proofs. The analytic identities in the preceding companions and their use here remain outside Lean.

From this directory with Python 3 and python-flint 0.9.0 run

~~~bash
python3 -BO companions/verify_period_three_phases.py
python3 -BO companions/verify_period_three_field.py
python3 -BO companions/verify_period_three_roots.py
python3 -BO companions/verify_pure109.py
~~~

For an independent numerical check of the partial zeta derivatives for all 76 classes, run `(cd companions && gp -fq -s 256M compare_period_three_stark.gp)` with PARI/GP. This optional comparison has no certified error bound.

## A fixed field from growing moduli

[Cyclic traces of elliptic gamma products over the cubic field of discriminant $-23$](companions/cyclic_gamma_traces.pdf) · [LaTeX source](companions/cyclic_gamma_traces.tex)

For $n\ge2$ prime to 19, [Theorem 1](companions/cyclic_gamma_traces.pdf#page=2) gives an algebraic integer generating the same degree-six field $E=K(\sqrt{\lambda-1})$ over $\mathbb Q$. It is a difference of two sums over periodic points of $\lambda=\beta^{-9}$. The proof compares successive residues with a cubic recurrence. The corresponding Witt coordinates also generate $E$. Direct division by $n$ fails at $n=4$.

* For prime $n\ne19$ one term per orbit suffices. [Section 7](companions/cyclic_gamma_traces.pdf#page=11) uses two auxiliary prime ideals of the same norm to express the summands in smoothed elliptic gamma values. Every input modulus has a prime factor of norm at least $n+1$.
* At $n=3$ there are 36 orbits, with moduli of norms 109 and 2,071. The [direct calculation](companions/verify_cyclic_trace.py) checks 1,080 instances of the third trace independently of the algebraic elimination.

This research draft builds on the discriminant $-23$ companion below. This note evaluates sums. The [period-three companion](companions/period_three_units.pdf) above recovers individual values at norms 109 and 2,071. The proofs await external review and have no Lean formalization.

Run with Python 3 and python-flint 0.9.0. The first and third scripts use only the standard library and local code.

~~~bash
python3 -BO companions/verify_cyclic_differences.py
python3 -BO companions/verify_cyclic_growth.py
python3 -IBO companions/verify_cyclic_labels.py
python3 -BO companions/verify_cyclic_trace.py
~~~

## Three elliptic gamma units at discriminant $-23$

[Elliptic gamma units for a cyclic sextic ray class field over the cubic field of discriminant $-23$](companions/sextic_gamma_units.pdf) · [LaTeX source](companions/sextic_gamma_units.tex)

The quadratic unit in [Paper 14, Section 5](complex_cubic_class_fields_coleman.tex) has trace $\beta^2$ for $\beta^3=\beta+1$. The new companion recovers this unit from complex gamma values and constructs a larger ray field. It takes the conjugate embedding $\Im\beta<0$ and the primes $\mathfrak q=(19,\beta-6)$ and $\mathfrak l=(7,\beta-5)$.

Put $\lambda=\beta^{-9}$, $T=(\lambda-1)/19$, $S=T/\lambda$, $U=(4+T+S)/7$, $\zeta=\exp(2\pi i/19)$. With $(d_1,d_2,d_3)=(6,9,1)$, the three quotients are

$$Z_k=\zeta^{-d_k}\frac{\Gamma(kU+1/19;T,S)}{\Gamma(kU-1/19;T,S)}.$$

* [Theorem 3](companions/sextic_gamma_units.pdf#page=5) and [Proposition 4](companions/sextic_gamma_units.pdf#page=9) compute a second trace with 133 contributions. Two differences of Fourier coefficients determine $u=-Z_1Z_2Z_3$ with $u+u^{-1}=\beta^2$ and $|u|>1$. Two further differences give the sum of the three units and the sum of their inverses.
* [Theorem 5](companions/sextic_gamma_units.pdf#page=10) and [Corollary 6](companions/sextic_gamma_units.pdf#page=12) give $\mathbb Q(Z_k)=H$, the narrow ray field of $\mathfrak q\mathfrak l$, and $\mathcal O_H=\mathcal O_K[Z_k]$. This field has degree 18 over the rationals. The three units form a basis modulo sign for the norm-one units over its degree-nine subfield.
* [Theorem 7](companions/sextic_gamma_units.pdf#page=13) gives the [Bergeron–Charollois–García conjecture](https://arxiv.org/abs/2311.04110) for $\mathfrak q$ and $\mathfrak q\mathfrak l$, for all ray classes and every allowed auxiliary prime. [Corollary 8](companions/sextic_gamma_units.pdf#page=16) computes the index of the smoothed units. [Corollary 9](companions/sextic_gamma_units.pdf#page=17) uses the BCG limit formula to give the Stark units $-1/u$ and $Z_3^{-2}$ with $N_{H/K(u)}(Z_3^{-2})=u^{-2}$.

This research draft builds on the edge and matrix theorems of the [discriminant $-31$ companion](companions/cubic_gamma_value.pdf). The analytic arguments await external review and have no Lean formalization. The two fixed moduli leave higher conductors and Hilbert’s twelfth problem in general open.

The first two checks use the Python standard library. The next five use python-flint 0.9.0. The optional PARI/GP comparison of all eight partial zeta derivatives is numerical and has no certified error bound.

~~~bash
python3 -IBO companions/verify_sextic_cones.py
python3 -IBO companions/verify_sextic_elimination.py
python3 -BO companions/verify_sextic_field.py
python3 -BO companions/verify_sextic_units.py
python3 -BO companions/verify_sextic_bcg.py
python3 -BO companions/verify_sextic_traces.py
python3 -BO companions/verify_sextic_signs.py --also-11
gp -fq companions/compare_sextic_stark.gp
~~~

## A complex elliptic gamma value at discriminant $-31$

[Elliptic gamma units for a ray class field of the cubic field of discriminant $-31$](companions/cubic_gamma_value.pdf) · [LaTeX source](companions/cubic_gamma_value.tex) · [Main manuscript, Corollary 3.5](complex_cubic_class_fields_coleman.pdf#page=11)

The [Bergeron–Charollois–García conjecture](https://arxiv.org/abs/2311.04110) predicts units and their Galois action from elliptic gamma values. This research draft gives a proof for **one field and modulus**, including both ray classes and every auxiliary ideal allowed in that conjecture. The proof awaits external review.

Take $\theta^3+\theta=1$ with positive imaginary part. Put $K=\mathbb Q(\theta)$, $\lambda=\theta^5$, $T=(\lambda-1)/11$, $S=T/\lambda$ and $\zeta=\exp(2\pi i/11)$. [Theorem 1](companions/cubic_gamma_value.pdf#page=1) gives

$$V=\zeta^2\frac{\Gamma(T-1/11;T,S)}{\Gamma(T+1/11;T,S)},\qquad V+V^{-1}=\theta+\theta^2,\qquad |V|>1.$$

This determines the complex value. The field $H=K(V)=K(\sqrt{-2-\theta})$ is the narrow ray class field of $(2+\theta)$, of degree six over the rationals. It lies outside $K\mathbb Q^{\rm ab}$. [Corollary 8](companions/cubic_gamma_value.pdf#page=17) gives a second quotient $w$ with $\mathcal O_H=\mathbb Z[w]$ and $\mathcal O_H^\times=\langle-1,\theta,w\rangle$.

* [Theorem 7](companions/cubic_gamma_value.pdf#page=12) computes a trace of a square at 33 points. The 22 extra points pair off. A lattice of index three reduces those products to powers of $V$. [Section 7](companions/cubic_gamma_value.pdf#page=15) compares this formula with the determinant and inverse of the operator. Two polynomial differences have a quadratic greatest common divisor.
* [Corollary 9](companions/cubic_gamma_value.pdf#page=17) gives $P_{13,1,0}=-V^{-7}$, $P_{17,1,0}=-V^{-8}$ and the signed base product $B=-V$. The earlier [regular integral](companions/beta_orbit.pdf#page=2) therefore vanishes and the [rational series](companions/cubic_moments.pdf#page=2) sums to one.
* [Theorem 10](companions/cubic_gamma_value.pdf#page=20) gives the unit and Artin reciprocity statements for every auxiliary ideal of prime norm $p\nmid 66$. Section 10 gives a finite rule for the sign. The two primes above 31 give opposite signs.

The first three checks use only Python. The last two use python-flint 0.9.0. They certify the embedding and compare the trace calculations and the eleven auxiliary prime ideals through norm 47. The analytic proofs are on paper and outside the Lean audit.

~~~bash
python3 -IBO companions/verify_third_edge.py
python3 -IBO companions/verify_sqpoly.py
python3 -IBO companions/verify_short_bridge.py
python3 -BO companions/verify_square_loc.py
python3 -BO companions/verify_auxiliary_signs.py
~~~

**What remains open.** Earlier drafts below describe the base phase as open at the time of those reductions. The new proof supersedes that status for the base. At conductor nine we have the product $\prod_j\mathscr A_{9,j}=V^4$. The three individual complex identities remain open, as do the higher layers and Hilbert’s twelfth problem in general. The [construction using elliptic units and cyclotomic differences](companions/abelian_cubic.pdf) uses radicals and is independent of this evaluation.

## Companion on complex norms

[Compatible integral smoothing in a cyclic tower](companions/compatible_smoothing.pdf) · [LaTeX source](companions/compatible_smoothing.tex)

The companion extends Gemini Neon’s calculation in revision `1196ea9`. [Theorem 3](companions/compatible_smoothing.pdf#page=3) and [Corollary 4](companions/compatible_smoothing.pdf#page=6) give exact complex norms and reduce the finite algebraicity and base sign assertions to the 27 complex equalities at conductor 81. [Theorem 6](companions/compatible_smoothing.pdf#page=8) and [Corollary 7](companions/compatible_smoothing.pdf#page=8) establish independence of the auxiliary primes on positive layers and give an explicit compatible square root.

[Theorem 8](companions/compatible_smoothing.pdf#page=9) identifies the logarithmic absolute values at all positive layers. [Theorem 9](companions/compatible_smoothing.pdf#page=10) lifts the original column through the entire tower with coefficients of absolute value at most eight, using the original ideals and two more over 47. Without the prescribed starting column, the two over 47 already suffice with height one.

[Theorem 10](companions/compatible_smoothing.pdf#page=12) extends smoothing to arbitrary ideals prime to $6\cdot11\cdot31$. Both primes above 17 together suffice at every layer. Adding the degree-two prime above 17 to the original pair also preserves the prescribed starting column.

[Corollary 12 and Theorem 13](companions/compatible_smoothing.pdf#page=14) certify the original pair through $m=3^{35}$ and show that every obstruction prime across the tower exceeds $3\cdot10^{24}$. [Theorem 14](companions/compatible_smoothing.pdf#page=16) gives a limiting density greater than $1-2\cdot10^{-18}$ for successful additional degree-one ideals of norm at most $x$ when the largest required layer $M$ tends to infinity with $M=O(x\log x)$. Whether the original pair suffices indefinitely remains open.

The first three commands use only the standard library. The last three use python-flint 0.9.0. The final check computes the large gcd for $3^{35}$ without constructing a column of that length. For the sieve and rational estimates alone run `python3 -IBO companions/verify_smoothing_tail.py`.

```bash
python3 -IBO companions/verify_compatible_smoothing.py
python3 -IBO companions/verify_complex_norm.py
python3 -IBO companions/verify_smoothing_ideals.py
python3 -BO companions/verify_base_phase.py
python3 -BO companions/verify_smoothing_ideals.py --full
python3 -BO companions/verify_smoothing_tail.py --full
```

## Direct periods throughout the cubic tower

[Removing the auxiliary prime from cubic elliptic gamma products](companions/wall_units.pdf) · [LaTeX source](companions/wall_units.tex)

[Theorem 1](companions/wall_units.pdf#page=1) expresses every canonical positive-layer product as the exponential of a series at one fixed pair of cubic periods. The character modulo 11 cancels the triangle correction. [Theorem 2](companions/wall_units.pdf#page=2) gives the finite moment criterion for this cancellation in arbitrary dimension.

The logarithms project exactly between positive levels. Their sum at each level is $4D_1-2\pi i$. [Theorem 6](companions/wall_units.pdf#page=6) uses that extra turn and exact Bernoulli sums to select the compatible square roots. The algebraic candidate in the normalization with product $u^2$ is **the negative** of the tabulated $V_3$ and its successive norms. The square is unchanged.

With python-flint 0.9.0 the full check evaluates all 39 positive entries and their signed roots to relative error below $10^{-30}$ against the candidates. These bounds leave the exact complex identities open.

```bash
python3 -B companions/verify_wall_units.py --full
```

## A single entire function for the cubic tower

[One planar product for a tower of cubic gamma values](companions/planar_phase.pdf) · [LaTeX source](companions/planar_phase.tex)

[Theorem 1](companions/planar_phase.pdf#page=1) recovers the complex products at every level from a single entire function of order two. Its zeros are the algebraic integers whose real embedding lies in $[0,1)$, viewed in the complex plane. The base uses exactly 86 arguments. The products are unchanged by multiplying the function by the exponential of any cubic polynomial.

[Theorem 3](companions/planar_phase.pdf#page=3) turns the gamma divisor into two differences and explains the correction at coincident points. [Theorem 5 and Corollary 6](companions/planar_phase.pdf#page=5) give the sharp decay exponent $4+10v_{11}(M)$ for this construction and exponentially accurate approximations to successive powers using a quadratic number of planar points. The positive-layer complex identities remain conjectural.

The python-flint 0.9.0 verifier checks the base and all three conductor-nine classes by exact arithmetic. It also compares the eleventh power at the base with the independent Lambert series, using 69,405 planar points and enclosing the relative discrepancy below $4\times10^{-8}$.

```bash
python3 -BO companions/verify_planar_phase.py
```

## The base value and its exponential correction

[Reflection and finite identities for a cubic canonical product](companions/pisot_reflection.pdf) · [LaTeX source](companions/pisot_reflection.tex)

[Theorem 1](companions/pisot_reflection.pdf#page=1) normalizes the entire function by exact subdivision of its zeros and computes its reflection constant. Put $v=1/(1-\theta^5)$ and $b=(218-52\theta+48\theta^2)/341$. [Theorem 4](companions/pisot_reflection.pdf#page=4) reduces the 86 factors at the base to one value of the normalized function $F$,

$$(-B)^{-1}=\theta^5\exp(\pi i b)F(v)^2.$$

The moduli of $F(v)$ and $F(1-v)$ are multiplicatively independent modulo algebraic numbers. The proof uses the known base metric. If $e^{\pi i c}F(v)$ is algebraic for any $c$ in the cubic field, then $c=b/2$ modulo rational numbers. The base evaluation now gives algebraicity for $c=b/2$ by the displayed square identity.

[Theorem 5](companions/pisot_reflection.pdf#page=6) determines the exact freedom left by the two functional equations on the tower. They allow independent phase changes in each bin when values are treated formally. The script for the base checks the integer identity and both scalar multipliers independently of the algorithm that generates the certificate.

```bash
python3 -IBO companions/verify_pisot_reflection.py
python3 -BO companions/verify_planar_single.py
```

## One recurrence across the three embeddings

[One recurrence for a cubic gamma value and its local measures](companions/cubic_moments.pdf) · [LaTeX source](companions/cubic_moments.tex)

[Theorem 1](companions/cubic_moments.pdf#page=2) builds one power series over the cubic field. At one it gives the inverse of the negative base product in the complex embedding and exactly one in the real embedding. Taking a trace now gives the absolutely convergent rational sum $\sum_{n\ge0}d_n=1$.

[Theorem 2](companions/cubic_moments.pdf#page=5) determines boundedness of the local measures at degree-one primes of type $(1,2)$ and the exact convergence radius at a failed test. [Theorem 7 and Corollary 8](companions/cubic_moments.pdf#page=8) recover global unit orbits and the winding number. For the input $[v]$, varying the weights detects the obstruction already in the first derivative.

[Theorems 9–11](companions/cubic_moments.pdf#page=10) compute differential transcendence degree modulo subdivision and prove exponential growth of the common denominators of the scaled power moments outside that subspace. [Corollary 12](companions/cubic_moments.pdf#page=17) shows that the generating function of the $d_n$ is differentially transcendental.

The check uses python-flint 0.9.0. It verifies the finite covers and exact identities and compares the recurrence with an independent Lambert series. The quadratic residual at the complex place is below $5\cdot10^{-57}$.

```bash
python3 -BO companions/verify_cubic_moments.py
```

## Reductions of the rational series at split primes

[Reduction of the rational test series at split primes](companions/split_reductions.pdf) · [LaTeX source](companions/split_reductions.tex)

[Theorem 1](companions/split_reductions.pdf#page=2) gives a set of primes of density $1/4900$ where the rational series has integral coefficients, radius one and divergent evaluation at one. Its reduction generates a geometric Kummer extension of degree divisible by eleven. All branches are regular over one and their average is $-5/11$ in the residue field.

[Theorem 4](companions/split_reductions.pdf#page=4) shows that at least one seventh of those geometric branches miss the value one at every admissible prime. For all but finitely many admissible primes, the three multipliers vary independently through eleventh roots of unity. In each orbit of 1,331 branches, **at most four** can give one. [Theorem 5](companions/split_reductions.pdf#page=6) proves that four is sharp for the coefficient equation. It is unknown whether a branch orbit attains four.

[Theorem 6](companions/split_reductions.pdf#page=8) follows three paths in the real cubic field to produce ramification after reduction. The genus divided by the degree grows at least logarithmically in the prime.

[Theorem 7](companions/split_reductions.pdf#page=10) extends the ramification bound to every nontrivial intermediate cover. For a fixed $c>0$ and all sufficiently large admissible primes $p$, every map to the projective line of degree below $c\log p$ factors through the natural projection. The geometric gonality is at least $\min(d,c\log p)$ where $d$ is the projection degree, hence at least 1,331 eventually. Growth of $d$ remains open.

The Python checks use only the standard library. They verify a matrix of rank 257, 1,650 parallel configurations and a unique minimum-cost determinant term for a second matrix of size 254. The C++17 check classifies 2,066,930 configurations after symmetry reduction. The finite exceptional sets are unspecified.

```bash
python3 -IBO companions/verify_split_reductions.py
python3 -IBO companions/verify_split_minor.py
build_dir=$(mktemp -d)
g++ -O3 -std=c++17 companions/verify_hit_bound.cpp -o "$build_dir/verify_hit_bound"
"$build_dir/verify_hit_bound"
```

## The least field of exponents for a special value

[Which exponents are needed for a complex number?](companions/exponent_fields.pdf) · [LaTeX source](companions/exponent_fields.tex)

This companion assumes the [complex Schanuel bound](https://math.mit.edu/~drew/schanuel/#schanuel). Start with the algebraic closure of the iterated exponential tower. Allow algebraic operations, arbitrary complex logarithms and powers with exponents from a subfield $H$ of that tower. [Theorem 1](companions/exponent_fields.pdf#page=1) proves that each number obtainable this way has a least, finitely generated field of exponents. It gives an exact criterion for joint linear disjointness and computes the transcendence degree of powers over a compositum even when the fields overlap.

[Theorem 7 and Corollaries 8–9](companions/exponent_fields.pdf#page=7) apply this to $F(v)$ and $F(1-v)$. Over the field of operations with abelian algebraic exponents these two values are algebraically independent. The ratio $F(1-v)/F(v)$ requires the complex cubic field, its phase requires the real cubic field, and its modulus requires the degree-six splitting field. These conclusions use only the metric. The new evaluation determines $B$ separately.

The verifier uses exact rational arithmetic to check the exponent ranks for all six subfields of the splitting field. The last column of the table has an additional hypothesis on $B$.

```bash
python3 -IBO companions/verify_exponent_fields.py
```

## A single series for the base phase

[A twisted Lambert series for the elliptic gamma product of discriminant $-31$](companions/lambert_reduction.pdf) · [LaTeX source](companions/lambert_reduction.tex)

[Theorem 1 and Corollary 2](companions/lambert_reduction.pdf#page=2) give $B=-\exp(-i\sqrt{11}\,\mathcal L)$ for the signed base product. The two periods in the series are related by a modular transformation. The known metric determines the imaginary part of $\mathcal L$. The base evaluation now gives the exact real equality $\sqrt{11}\Re\mathcal L=-\arg u$ on the principal branch.

[Theorem 4](companions/lambert_reduction.pdf#page=6) proves algebraic independence of the variable series and its indicated exponential over a field containing classical modular functions. This is a result about functions. [Theorem 6 and Corollary 7](companions/lambert_reduction.pdf#page=7) reconstruct the function from a Laplace integral, a mixed series and an explicit constant of phase $\pi/2$. The verifier compares the gamma products, the direct series and the reconstruction using python-flint 0.9.0.

[Theorem 8 and Lemma 9](companions/lambert_reduction.pdf#page=10) identify the constant with a period of a CM elliptic curve of discriminant $-11$ and compute the integral modular-symbol lattice. [Theorem 10](companions/lambert_reduction.pdf#page=12) gives an equivalent field-membership criterion for the remaining phase. It also rules out expressing any nonzero power of the residual exponential using the indicated periods and metabelian algebraic numbers alone.

```bash
python3 -B companions/verify_lambert_reduction.py
python3 -IBO companions/verify_lambert_symbols.py
```

## An ideal sum for the base angle

[An ideal sum for the phase of the elliptic gamma product of discriminant −31](companions/lambert_ideals.pdf) · [LaTeX source](companions/lambert_ideals.tex)

[Theorem 1](companions/lambert_ideals.pdf#page=1) separates the known absolute value from a weighted sum over ideals. Changing summation order contributes exactly two thirds of the argument of the fundamental unit. The weighted series has sharp ordinary and absolute convergence thresholds $2/3$ and $1$ for individual ideals. The finite check compares the orbit calculation for 3,453 ideals with counts from the Euler factors through norm 8,000.

[Theorem 4](companions/lambert_ideals.pdf#page=6) recovers every positive layer by twisting the same ideal sum with even Dirichlet characters. An explicit cubic Gauss sum supplies the factor, and a second correction vanishes at conductor 9 and is nonzero for every primitive twist thereafter.

[Corollary 6](companions/lambert_ideals.pdf#page=9) gives a necessary condition for the proposed class-field construction. If all the ratios between entries above the same lower index lie in $K^{\rm ab}$, every primitive angular value $Z_\lambda(1)/\pi^2$ at that level is transcendental. Independently of this hypothesis, rigorous bounds give $1.48<|Z_\lambda(1)|<3.48$ for all 26 primitive even characters through conductor 81. These bounds use the rapidly converging logarithm series. The separate ideal check truncates at norm 8,000 and does not bound the missing ideal tail.

```bash
python3 -BO companions/verify_lambert_ideals.py
python3 -B companions/verify_lambert_twists.py
python3 -B companions/verify_wall_units.py --full
```

## Nonvanishing and the distribution of angular twists

[Nonvanishing of cubic angular twists in a cyclotomic tower](companions/angular_nonvanishing.pdf) · [LaTeX source](companions/angular_nonvanishing.tex)

[Theorem 1 and Corollary 2](companions/angular_nonvanishing.pdf#page=2) give $-\sqrt{31}\,\mathbb E_Q Z_\lambda(1)>4$ for the primitive even characters at every $Q=3^k$ with $k\ge2$. If every relative phase $x_j/\overline{x_j}$ at a level is algebraic, **every** $Z_\lambda(1)/\pi^2$ there is transcendental. This removes the earlier assumption about the abelian field of definition.

[Theorem 4](companions/angular_nonvanishing.pdf#page=5) proves unconditionally that the proportion of nonzero twists tends to one. The limiting distribution has a density on the complex plane. The proof uses a random multiplicative model and two inert primes. Isolated zeros and the algebraicity of the proposed units remain open.

[Theorem 7](companions/angular_nonvanishing.pdf#page=8) proves that algebraicity of all relative products at a level forces every ratio $Z_\lambda(1)/L_\mu(1)$ there to be transcendental. The two characters can differ. [Theorem 8 and Proposition 9](companions/angular_nonvanishing.pdf#page=9) bound how many algebraic ratios partial membership permits.

[Corollary 10](companions/angular_nonvanishing.pdf#page=11) gives 52 linearly independent classes through conductor 81 for the comparison values built from the algebraic candidates. For the analytic values this follows if a relative unit realizes a nonzero multiple of the metric and each gamma product ratio $\mathcal A_{81,j}/\mathcal A_{81,0}$ has a positive power in $K^{\mathrm{ab}}$. These hypotheses remain open.

The verifier uses NumPy and python-flint for the finite estimates, including all five small conductors and two lists of residue classes that control every higher level. The limiting argument is a proof on paper.

```bash
python3 -B companions/verify_angular_nonvanishing.py
```

## Winding numbers and the joint distribution of size and angle

[A winding number criterion for planar densities of random Dirichlet series](companions/prime_windings.pdf) · [LaTeX source](companions/prime_windings.tex)

[Theorem 1 and Corollary 2](companions/prime_windings.pdf#page=1) give a density criterion for $\sum c_n X(n)$ with independent uniform prime phases extended completely multiplicatively. If $\sum n^\epsilon |c_n|^2<\infty$ for some $\epsilon>0$, infinitely many primes dividing the support suffice. No Euler product is required.

[Theorem 3](companions/prime_windings.pdf#page=3) gives an exact Fourier test under a separate exponential moment condition at each prime. The law has a planar density or is carried by a set of area zero. [Section 2](companions/prime_windings.pdf#page=4) classifies bounded exponents and constructs smooth examples outside that hypothesis with any prescribed singular mass.

[Theorem 5](companions/prime_windings.pdf#page=6) proves a joint four-dimensional limiting density for the normalized transforms of the log-moduli and angles of the cubic products. A pole in the odd twist forces infinitely many primes into the quotient of the two random series. This is a distribution result over characters. It leaves individual special values open.

The verifier checks the first active primes at 13 and 17, inert-factor cancellation through norm 216 and the finite calculation of the odd residue. The infinite-dimensional argument is on paper.

```bash
python3 -B companions/verify_prime_windings.py
```

## Large projections of even twists

[Large values of even cubic twists from a pole in the odd family](companions/cubic_resonance.pdf) · [LaTeX source](companions/cubic_resonance.tex)

[Theorem 1](companions/cubic_resonance.pdf#page=1) transfers a pole of one odd twist to large values in the primitive even family. Fix $0<\delta<1$ and a direction in the plane. For every sufficiently large $Q=3^k$, at least $Q\exp(-(\log Q)^\delta)$ characters give a projection of $Z_\lambda$ larger than $c\log\log Q$. This also holds for $Z_\lambda/L_\lambda$, with a separate count. The proof gives a convex hull bound for mixed powers.

[Corollary 4](companions/cubic_resonance.pdf#page=6) gives explicit thresholds. Two exact sums at 13 distinguish the angular and Hecke coefficients. The verifier checks these sums, the rotations at two and eighteen finite character averages.

```bash
python3 -B companions/verify_cubic_resonance.py
```

## Elliptic products for the missing angle

[Elliptic products on a single curve for the complex cubic gamma phases](companions/elliptic_return.pdf) · [LaTeX source](companions/elliptic_return.tex)

[Theorem 1](companions/elliptic_return.pdf#page=2) and [Theorem 4](companions/elliptic_return.pdf#page=5) recover both Lambert rectangles together at every level. The same elliptic curve and translation give the full complex product as a limit. At the base, the proposed algebraic identity is equivalent to a condition on which quadrants the resulting trace errors visit infinitely often.

[Theorem 3](companions/elliptic_return.pdf#page=4) proves that the largest order for $M$ copies of the character in this family of integral lifts is $5+10v_{11}(M)$. [Section 7](companions/elliptic_return.pdf#page=8) accelerates convergence by taking successive eleventh roots. At the seventh return the first root step has relative error below $10^{-30}$ against the analytic target.

[Theorem 5](companions/elliptic_return.pdf#page=6) proves differential algebraic independence across the tower as functions of the translation variable. Neither this result nor the finite precision comparisons settle the special value at $1/11$.

```bash
python3 -B companions/verify_elliptic_return.py
```

## The base product as one elliptic gamma ratio

[A single elliptic gamma ratio and a cubic phase at the eleven fixed labels](companions/parabolic_orbit.pdf) · [LaTeX source](companions/parabolic_orbit.tex)

For $\lambda=\theta^5$, $T=(\lambda-1)/11$, $S=T/\lambda$ and $\zeta=\exp(2\pi i/11)$, [Theorem 1](companions/parabolic_orbit.pdf#page=1) gives

$$B=-\zeta^2\frac{\Gamma(T-1/11;T,S)}{\Gamma(T+1/11;T,S)}.$$

The proof matches the divisors over five successive powers of the cubic unit, cancels the shift factors and reduces the ambiguity to roots of unity of order dividing 22. The 192-bit verifier resolves all ten nonzero labels. [Corollary 4](companions/parabolic_orbit.pdf#page=4) expresses $B=-u$ as a single contour integral evaluation, now a consequence of the base identity.

[Theorem 5](companions/parabolic_orbit.pdf#page=4) gives an order-ten shift equation for the moving moment and proves differential independence of ten successive translates. The finite identities allow a phase change at the level of germs. [Theorem 6](companions/parabolic_orbit.pdf#page=7) constructs a series from consecutive products of one theta quotient. Its simple poles are exactly $X_0\lambda^m$ for $m\ge0$. Every pole occurs. The base product is $B=-\lambda\zeta^8X_0^2$, so the base evaluation gives a polynomial identity for the first pole. The verifier checks the shift matrix, the first three theta segments and the coefficient bound ruling out missing poles.

```bash
python3 -B companions/verify_parabolic_orbit.py
```

## A uniform gap in the elliptic test

[A uniform gap for the cubic return test](companions/return_gap.pdf) · [LaTeX source](companions/return_gap.tex)

[Theorem 1](companions/return_gap.pdf#page=1) turns the proposed base identity into a sequence of tests on one elliptic curve. If it holds, the real part of every score exceeds $0.98$. Otherwise some score has real part below $0.88$. Passing through $V$ bounds the angular error by $\pi/(6\cdot11^V)$.

[Theorem 2](companions/return_gap.pdf#page=3) reduces the field operation count to $\widetilde O((v+1)^{3/2})$ by evaluating intervals together and grouping the large exponents. The precision analysis applies to the direct thirteen-row recurrence. [The finite checks](companions/return_gap.pdf#page=6) compare its first three scores with a separate Lambert sum to within $10^{-50}$. No finite prefix establishes the identity.

```bash
python3 -B companions/verify_return_gap.py
```

## Differential independence as the periods vary

[Differential independence of elliptic gamma functions and one-period products at torsion points](companions/gamma_torsion.pdf) · [LaTeX source](companions/gamma_torsion.tex)

[Theorem 1](companions/gamma_torsion.pdf#page=2) and [Theorem 6](companions/gamma_torsion.pdf#page=10) treat the periods $z$ and $Mz$ for $M\in\mathrm{SL}_2(\mathbf Z)$ moving infinity. At level $N>2$ the gamma functions have differential transcendence degree $J_3(N)/2$, where $J_k(N)=N^k\prod_{p\mid N}(1-p^{-k})$. Over the smaller field of germs specified in the paper, adjoining the one-period sums adds $J_2(N)/2$. At level 11 the combined degree is $665+60=725$.

[Corollary 7](companions/gamma_torsion.pdf#page=12) gives joint differential algebraic independence for the two Lambert rectangles with arbitrary odd periodic weights chosen from a basis. This rules out a functional identity of the stated type along the whole curve. An identity at the cubic point remains possible. The script tests the finite rank matrices for $2\le N\le16$ and all ten theta multipliers at the cubic point.

```bash
python3 -B companions/verify_gamma_torsion.py
```

## Continuation and the limits of the pointwise relations

[Continuation of a cubic angular Dirichlet series and a pole in the odd twists](companions/lambert_continuation.pdf) · [LaTeX source](companions/lambert_continuation.tex)

[Theorem 1](companions/lambert_continuation.pdf#page=2) continues the angular series and all even periodic twists of period prime to eleven that are invariant under the fundamental unit to $\Re s>-1$. The odd quadratic norm twist modulo three has a simple pole at one with residue $-8\pi^2/(9\sqrt{1023})$. [Corollary 4](companions/lambert_continuation.pdf#page=6) gives error $O_\epsilon(X^{-2+\epsilon})$ at one with a smooth cutoff. The constant obtained using Roth's theorem is ineffective. The ball calculation checks the residue and two finite Gaussian comparisons.

[What do the torsion point relations determine in the cubic tower?](companions/phase_deformations.pdf) · [LaTeX source](companions/phase_deformations.tex)

[Theorem 1](companions/phase_deformations.pdf#page=2) realizes every real change of logarithmic angles compatible with the norm equations, while preserving all absolute values, triangle sums, reflections, equivariance and lattice distributions. The auxiliary smoothing products vary consistently. [Section 4](companions/phase_deformations.pdf#page=5) shows that even fixing all the residues in the preceding theorem permits a scalar variation. The pointwise equations do not prescribe the defining analytic series or a meromorphic interpolation.

```bash
python3 -B companions/verify_lambert_continuation.py
python3 -IBO companions/verify_phase_deformations.py
```

## Differential identities as the argument varies

[Differential identities for elliptic gamma functions on commensurable lattices](companions/cone_identities.pdf) · [LaTeX source](companions/cone_identities.tex)

[Theorem 1](companions/cone_identities.pdf#page=1) computes the differential transcendence degree for fixed cubic periods by the rank of an integer matrix. It allows different cones, full lattices and affine changes of argument over the cubic field. [Theorem 3 and Corollaries 4–5](companions/cone_identities.pdf#page=4) classify rescalings and show that the base sign can change while all positive levels remain fixed. Requiring commutation with all field dilations and one nonzero translation in the field removes every such rescaling.

[Corollary 6](companions/cone_identities.pdf#page=5) proves joint differential algebraic independence of the moving base product and both halves of every positive level over a field containing all affine substitutions into the planar function. Thus the one-value formula at the marked origin cannot extend to a functional identity of this kind. The base evaluation concerns the single marked value.

## Differential identities for arbitrary complex scales

[Differential identities for planar products from projected lattices](companions/planar_identities.pdf) · [LaTeX source](companions/planar_identities.tex)

[Theorem 1](companions/planar_identities.pdf#page=2) classifies all algebraic differential identities among $F((z-a)/\beta)$ with arbitrary complex $a$ and nonzero complex $\beta$, over the field of differentially algebraic meromorphic functions. Draw the edges $a\to a+\beta$ separately for each additive subgroup $\beta\mathcal O$. A spanning forest in each graph gives a differentially independent family. Subdivision and reflection express every remaining function in those families.

[Theorems 2 and 4](companions/planar_identities.pdf#page=2) give an endpoint matrix for products from projected lattices, with a proof by moving the real windows. [Theorem 5](companions/planar_identities.pdf#page=6) determines the intersections of the differential fields generated by all translates at different scales. In one unit class a finite intersection is generated by iterated multiplicative differences. Infinitely many distinct scales up to sign leave just the coefficient field.

[Corollary 6](companions/planar_identities.pdf#page=8) shows why even this full family of identities still permits rescaling the marked function $F(z+v)$. Such a differential automorphism fixes constants and need not commute with evaluation at zero. The trace of the square now fixes the base phase.

## A spectral formula for the angle

[The cubic elliptic gamma phase and the special values of a spectral Dirichlet series](companions/hecke_slit.pdf) · [LaTeX source](companions/hecke_slit.tex)

[Theorem 1](companions/hecke_slit.pdf#page=2) and [Theorem 3](companions/hecke_slit.pdf#page=4) recover the base angle and every primitive twist from Hecke values at zero. The test function is a branch of the argument on a torus cut along a single line segment. [Theorem 5](companions/hecke_slit.pdf#page=6) continues the resulting spectral Dirichlet series meromorphically to the whole plane. Its only possible poles are simple poles at negative odd integers. [Section 8](companions/hecke_slit.pdf#page=13) proves that the base series has a pole at $-1$ with residue between $-0.434901960$ and $-0.434901957$.

[Theorem 6](companions/hecke_slit.pdf#page=11) evaluates every negative even value algebraically. For any primitive even character of conductor $Q=3^k\ge27$, [Theorem 7](companions/hecke_slit.pdf#page=12) shows that the single value at $-2$ generates $\mathbb Q(r,\sqrt{31},\zeta_{Q/9})$, where $r$ is the real root of $r^3+r=1$. Even the normal closure of the fields from all negative even values misses the proposed quadratic extension ramified at eleven. The phase requires the value at zero. At the base the identification with the unit follows from the complex evaluation.

[Theorem 8](companions/hecke_slit.pdf#page=15) recovers the coefficients of any finite combination of the base series and primitive twists from any tail of its residues at negative odd integers. Every nonzero combination has infinitely many poles. This inversion recovers the arithmetic weights.

[Theorems 9 and 10](companions/hecke_slit.pdf#page=21) connect the first moment of the normalized residues to a sum over coprime pairs. For all angular parameters outside a countable set, every zero of its Dirichlet $L$-function denominator survives as a pole of full order. [Equation (39)](companions/hecke_slit.pdf#page=23) recovers the supremum of the real parts of the zeros from the growth of a mean square. This gives an equivalent growth criterion for the family of twists, without proving any new zero-free region. [Theorem 11](companions/hecke_slit.pdf#page=24) evaluates the difference of the two Lambert sums by a Barnes derivative. The first moment is provably nonzero at the base and at conductor nine.

```bash
python3 -B companions/verify_hecke_slit.py
python3 -B companions/verify_hecke_odd.py
python3 -B companions/verify_hecke_inverse.py
python3 -B companions/verify_hecke_moment.py
```

## The first pole and a common zero of integer series

[A regular integral for the first pole and the eleven theta characters](companions/beta_orbit.pdf) · [LaTeX source](companions/beta_orbit.tex)

[Theorems 1 and 2](companions/beta_orbit.pdf#page=2) express the quadratic identity as the vanishing of a regular integral, or equivalently as the existence of a common zero of three integer power series in a rational box. The first two series have exactly one common zero in the box. It is simple. The new base identity gives exact vanishing of the third at that point.

[Theorem 3](companions/beta_orbit.pdf#page=4) shows that the integrand belongs to the span of balanced elliptic beta densities at the same periods with elliptic coefficients of level $N$ exactly when $11\mid N$. [Theorem 4](companions/beta_orbit.pdf#page=7) gives one density and a multiplier with exactly thirty separated terms. The lower bound concerns this multiplier. Identities obtained after integration are still possible.

The check uses python-flint 0.9.0. It encloses the Jacobian on the entire box, verifies the fixed labels and tests the separated formula at two complex arguments.

```bash
python3 -BO companions/verify_beta_orbit.py
```

## Simple common zeros near the boundary

[Polynomial relations at simple zeros of the cubic elliptic gamma series](companions/cubic_zero_locus.pdf) · [LaTeX source](companions/cubic_zero_locus.tex)

[Theorem 1](companions/cubic_zero_locus.pdf#page=1) determines all polynomial relations in the product coefficients, the two parameters and the two theta values that hold at every common zero of the first two integer series. Even restricting to simple zeros with $|u|<|v|$ near any prescribed point of the boundary torus gives just the defining linear and reciprocal relations.

[Theorem 2](companions/cubic_zero_locus.pdf#page=2) counts simple zeros in explicit regions with main term proportional to $n^2$ and error $O(n)$. The third series is larger than $\exp(0.8n)$ in absolute value at those zeros. This leaves the isolated cubic zero and its additional symmetries as a separate question.

The interval verifier uses python-flint 0.9.0 to check the contraction, separation of the three dominant terms, Jacobian and Wronskian.

```bash
python3 -BO companions/verify_cubic_zero_locus.py
```

## The full characteristic polynomials of ten elliptic integral operators

[A determinant and inversion formula for elliptic periods and the cubic gamma phase](companions/elliptic_period_matrix.pdf) · [LaTeX source](companions/elliptic_period_matrix.tex)

[Theorem 1](companions/elliptic_period_matrix.pdf#page=2) computes the three characteristic coefficients of ten rank-three integral operators in terms of $V=-B$. They have a common determinant $(-s)^3 V^{9/2}$ with $s=(\lambda-1)/\sqrt{\lambda}$. The reflected operators recover the inverses up to conjugacy and a scalar. The repeated argument requires a derivative in each basis.

[Theorem 2](companions/elliptic_period_matrix.pdf#page=3) gives a determinant and inverse in any size $n\ge2$ by applying the type $A$ elliptic beta integral to the determinant and its cofactors. [Corollary 4](companions/elliptic_period_matrix.pdf#page=7) recovers the regular integral as a weighted trace. Fourier inversion recovers the chosen square root of $V$ from the traces. The new trace of the square determines it algebraically.

The verifier uses python-flint 0.9.0. It checks the label arithmetic and independently integrates all nine matrix entries for the first character on two displaced contours. The three nonleading characteristic coefficients agree with the formulas using the independent Lambert series to within $10^{-18}$.

```bash
python3 -BO companions/verify_elliptic_period_matrix.py
```

## Changing the periods and moving the contour

[Changing the periods in the first-pole integral and the rarefied elliptic beta density](companions/rarefied_periods.pdf) · [LaTeX source](companions/rarefied_periods.tex)

[Theorem 1](companions/rarefied_periods.pdf#page=2) proves that divisibility of the coefficient level by eleven is still necessary and sufficient for finite interpolation of the regular integrand in the stated class, even with arbitrary periods, affine changes and derivatives of balanced rarefied densities.

[Theorem 6](companions/rarefied_periods.pdf#page=8) identifies precisely ten independent combinations among ninety integrands that telescope under the original shift with elliptic multipliers. One combination integrates to one on the displaced cycle after normalization. [Theorem 8](companions/rarefied_periods.pdf#page=10) accounts for the crossed residues and identifies the ninety corrected periods with ten matrices of common nonzero determinant. The new base result evaluates the regular integral separately.

The python-flint 0.9.0 verifier checks the label signs and independently integrates two identities on a displaced contour.

```bash
python3 -BO companions/verify_rarefied_periods.py
```

## Fields and denominators of the spectral values

[Fields and denominators of the negative even spectral values for the cubic of discriminant $-31$](companions/hecke_even_field.pdf) · [LaTeX source](companions/hecke_even_field.tex)

[Theorem 1](companions/hecke_even_field.pdf#page=1) proves that **every** strictly negative even value of the original spectral series generates the full field generated at $-2$. Both primitive twists at conductor nine vanish at these indices. The proof compares conjugates using exact reduction for $1\le k<1400$ and a certified saddle point for $k\ge1400$.

[Theorem 5](companions/hecke_even_field.pdf#page=6) detects complete splitting. For any odd prime $p$, the rational integer denominator of $\mathcal D_1(1-p)$ is prime to $p$ exactly when $p$ splits completely in the cubic field. The theorem gives the exact denominator exponent at $(1-p)p^n$ as well. [Corollary 6](companions/hecke_even_field.pdf#page=8) extends the algebraic test to every cubic field outside an explicit finite set of primes. This determines the field up to isomorphism by Chebotarev. The analytic spectral construction here is specific to discriminant $-31$.

```bash
python3 -B companions/verify_hecke_even_field.py
```

## Interpolation at odd primes

[A Frobenius obstruction and a $p$-adic logarithm for the even spectral values of a complex cubic](companions/hs_kummer.pdf) · [LaTeX source](companions/hs_kummer.tex)

For every odd prime, some embedding obstructs meromorphic interpolation of the original values $\mathcal D_1(-2k)$ on at least one branch. The obstruction occurs near weight zero at [unramified nonsplit primes](companions/hs_kummer.pdf#page=2) and at 31, and near weight one at [completely split primes](companions/hs_kummer.pdf#page=4). The usual Euler correction to the Bernoulli moments gives the same obstruction.

[Theorems 5 and 6](companions/hs_kummer.pdf#page=6) construct a modified sequence with Kummer congruences. Its principal value at zero is $\log_p(H_p)/(2ip^2)$, where $H_p$ generates the cubic splitting field. [Corollary 7](companions/hs_kummer.pdf#page=8) proves that cycling the roots gives a transcendental ratio of principal values at every odd prime other than 31. This logarithm belongs to the modified measure.

```bash
python3 -IBO companions/verify_hs_kummer.py
```

## A zeta derivative that fixes the square-root signs

[A single zeta derivative for cubic gamma products and their compatible square roots](companions/slit_derivative.pdf) · [LaTeX source](companions/slit_derivative.tex)

Moving the argument cut to the segment for $1+\theta$ keeps every contributing ideal off the cut. [Theorem 2](companions/slit_derivative.pdf#page=2) gives an entire series over ideals for each norm class, zero at every nonpositive integer. Exponentiating its derivative at zero gives the complex gamma product. Taking half the derivative before exponentiating gives its compatible square root with the sign fixed. A single integer cone sum accounts for the change in logarithm. [Corollary 6](companions/slit_derivative.pdf#page=6) covers the base by omitting just the prime $(1+\theta)$.

[Corollary 4](companions/slit_derivative.pdf#page=4) shows that the translated spectral series is entire and all its strictly negative even values vanish. Algebraicity of the exponentiated derivatives remains open. The verifier compares two cone computations and checks the signs independently by Bernoulli corrections at 13 and 17 through conductor 81.

```bash
python3 -B companions/verify_slit_derivative.py
```

## A single cone and a rational test for the predicted cubic unit

[One cone for the cubic gamma phases and products in the cubic field](companions/mixed_barnes.pdf) · [LaTeX source](companions/mixed_barnes.tex)

[Theorem 1](companions/mixed_barnes.pdf#page=2) evaluates the entire real contribution to the slit derivative. Two translates of one cone give a single complex Barnes derivative and an even integral correction by the cubic unit. [Theorem 3](companions/mixed_barnes.pdf#page=4) turns the derivative into explicit products in the cubic field. [Theorem 6](companions/mixed_barnes.pdf#page=6) gives simultaneous congruences at three.

[Theorem 5](companions/mixed_barnes.pdf#page=5) gives a rational sequence $S_v$ using only these products and traces. The identity $B=-u$ now gives $|S_v|<1/1000$ for every index. The verifier computes $\lfloor10^{12} S_0\rfloor=126781$ exactly.

[Theorem 7](companions/mixed_barnes.pdf#page=7) finds the smallest interpolation cutoff for integer weights on reciprocal nodes. [Lemma 8 and Theorem 9](companions/mixed_barnes.pdf#page=8) use a multiplication table to obtain error $O_R(2^{-D})$ with lattice indices $O_R(D^2)$ and no root extraction. The exponents may be large. [Theorem 10](companions/mixed_barnes.pdf#page=11) handles arbitrary finite supports.

```bash
python3 -B companions/verify_mixed_barnes.py
```

## Inert primes in the finite cubic products

[Inert primes in the cubic field products for the elliptic gamma phase](companions/prime_barnes.pdf) · [LaTeX source](companions/prime_barnes.tex)

[Theorem 1](companions/prime_barnes.pdf#page=1) proves exponential growth of both sides of the reduced norm fraction for every nontrivial multiplicative combination, even with accelerating powers. For the rational base test, the inert-prime contribution to the logarithm of its denominator is asymptotic to $CN$ with an explicit $C>1/2$. This rules out a bounded-denominator argument for the missing phase.

[Theorem 2](companions/prime_barnes.pdf#page=2) gives a Gaussian limit for the valuation vector at every fixed inert prime. [Theorem 5](companions/prime_barnes.pdf#page=5) proves full rank at every layer by computing the exact pole orders in characteristic three. The argument reduces to three polynomials at conductor nine.

At fixed layer and depth, with cutoff uniform through $X$, [Theorem 9](companions/prime_barnes.pdf#page=9) proves that the valuations become uniform modulo $n=3^a$ exactly when $n=o(\sqrt{\log X})$. [Corollary 10 and Theorem 11](companions/prime_barnes.pdf#page=10) identify the obstruction for other moduli, prove a lattice local limit law and give the distribution at the transition. None of these local results decides the real limit.

```bash
python3 -IBO companions/verify_prime_barnes.py
```

## The conductor cut and the order of differentiation

[The conductor cut in an angular cubic zeta function](companions/conductor_cut.pdf) · [LaTeX source](companions/conductor_cut.tex)

[Theorem 1](companions/conductor_cut.pdf#page=2) moves the argument cut to the prime over 11 while retaining all ideals. The two derivatives continued along the axis recover the base logarithm up to $2\pi i\cdot488/1089$. Taking the derivative along the diagonal instead strictly increases the modulus after exponentiation, so that prescription cannot give the proposed unit.

[Theorem 3](companions/conductor_cut.pdf#page=5) gives meromorphic continuation in two variables for rational cuts missing the support and even periodic weights invariant under the fundamental unit, with period prime to 11. [Theorem 4](companions/conductor_cut.pdf#page=7) determines exactly which cuts retain the leading pole for primitive even twists of three-power conductor. The script checks the Laurent coefficients, the correction and both example cuts at conductors 9 and 27.

```bash
python3 -B companions/verify_conductor_cut.py
```

## Bernoulli corrections to the cubic gamma products

[Bernoulli corrections to cubic elliptic gamma products](companions/bernoulli_defect.pdf) · [LaTeX source](companions/bernoulli_defect.tex)

[Theorems 1 and 3](companions/bernoulli_defect.pdf#page=2) separate the two ordinary gamma products in every norm class at every positive level. The scaled Bernoulli coefficients for the edges at 13 and 17 are 8 and 2 modulo 9. Thus the quotient of their absolute values is always transcendental. The two-digit calculation treats the singular norm fibres separately.

[Corollary 6 and Theorem 7](companions/bernoulli_defect.pdf#page=7) give multiplicative rank two modulo positive algebraic numbers and extend the comparison to ideals with cyclic additive quotient. [Theorem 8](companions/bernoulli_defect.pdf#page=9) uses the external independence theorem for logarithms. For each such ordinary product at least 2, 3 and 4 moduli are transcendental at conductors 9, 27 and 81 respectively. At least four remain transcendental per layer thereafter. The final statement on algebraic independence uses the stronger Schanuel bound. Algebraicity of the corrected products remains open.

The first script uses exact rational arithmetic through conductor 81. The other two use python-flint 0.9.0 to check the original infinite products at conductor 9 and all 79,065 interval determinants for Theorem 8.

```bash
python3 -IBO companions/verify_bernoulli_defect.py
python3 -BO companions/verify_bernoulli_values.py
python3 -B companions/verify_bernoulli_minors.py
```

## From algebraic metrics to relative units

[From algebraic metrics to relative units in a cubic tower](companions/metric_descent.pdf) · [LaTeX source](companions/metric_descent.tex)

At any positive layer $m=3^n$, assume the logarithm statement (L) and algebraicity of the squared absolute values $g_j$. [Theorem 1](companions/metric_descent.pdf#page=2) recovers a rational basis of relative units. Each denominator is exactly the degree of $g_j$ over the normal closure of the layer. Normality at two indices distinct modulo three forces a single orbit of integral units, up to a change of generator. [Corollary 6](companions/metric_descent.pdf#page=4) tests the generator. [An example at conductor 27](companions/metric_descent.pdf#page=5) shows why the determinant and projection identities alone cannot replace two normality tests by one.

[Theorem 8](companions/metric_descent.pdf#page=5) allows $n$ suitably placed entries to be omitted from the algebraicity hypothesis. [Theorem 9](companions/metric_descent.pdf#page=6) gives joint algebraic independence of the $m$ Hecke values and $m$ angular values if positive powers of all the analytic products lie in the maximal abelian extension of the cubic field. The arithmetic hypotheses on the products remain open.

```bash
python3 -IBO companions/verify_metric_descent.py
```

## Regulator and unit lattices

[Relative regulator test](companions/relative_regulator.pdf) · [LaTeX source](companions/relative_regulator.tex)

For the half-vector of predicted logarithms the ratio of covolumes equals twice the order of the cokernel of extension of ideal classes. If this vector belongs to the lattice of logarithms of norm-one units, the corresponding unit generates the full layer over the rationals. Containment and equality of complex phases remain open.

[Corollary 3](companions/relative_regulator.pdf#page=3) proves multiplicative independence in ranks 3, 9 and 27. [Theorem 4](companions/relative_regulator.pdf#page=4) and [Theorem 5](companions/relative_regulator.pdf#page=6) prove the exact candidate index formula through conductor 81. The index is 2 at conductors 9 and 27, and the respective squared indices are 16 and 1024. At conductor 81 the relative class group quotient has order below $8.8\cdot10^{26}$ with at most four prime factors counting multiplicity. Each exceeds 500,000 and has order 1, 2 or 3 modulo 27. Triviality remains open. [Theorem 6](companions/relative_regulator.pdf#page=10) proves that membership of the predicted vector is equivalent to membership of its half.

Run the checks from this directory with python-flint 0.9.0, assertions enabled, and PARI/GP. The conductor-27 check tests 131,443 primes.

```bash
python3 -B companions/verify_unit_determinants.py
gp -fq -s 512M companions/verify_relative_index.gp
python3 -B companions/verify_conductor_27.py
python3 -B companions/verify_relative_81.py
python3 -B companions/verify_quartic_transfer.py
```

## Recovering the field from one complex absolute value

[What a single complex absolute value determines in an abelian extension](companions/abelian_intersections.pdf) · [LaTeX source](companions/abelian_intersections.tex)

[Theorem 1](companions/abelian_intersections.pdf#page=1) gives one local reciprocity automorphism at 11 for the entire tower. If $Z$ is in an abelian extension of the cubic and has the same absolute value as a primitive relative unit $W$, then $Z/\tau Z=W^2$ generates the predicted field over $\mathbf Q$. [Theorems 2 and 3](companions/abelian_intersections.pdf#page=2) compute intersections of maximal abelian extensions using finite groups. [Theorem 5](companions/abelian_intersections.pdf#page=4) explains the cubic case and gives a quartic exception with quaternion Galois group.

Given the metric identity, [Corollary 6](companions/abelian_intersections.pdf#page=6) reduces the analytic equality to abelian membership of some positive power and an absolute degree indivisible by four. The base metric is known. At the three positive layers [Theorem 8 and Proposition 9](companions/abelian_intersections.pdf#page=7) also give tests using the external logarithmic independence input (L). Membership for the analytic products remains open. The finite checks use the Python standard library.

```bash
python3 -IBO companions/verify_abelian_intersections.py
```

## Degree tests for the cubic elliptic gamma conjecture

[Algebraic numbers of prescribed modulus and the cubic elliptic gamma conjecture](companions/phase_degrees.pdf) · [LaTeX source](companions/phase_degrees.tex)

[Theorem 1](companions/phase_degrees.pdf#page=2) classifies all algebraic numbers of the proposed modulus whose absolute degree is indivisible by four. They are the proposed unit and its conjugate, each up to sign. No abelian extension is assumed. [Theorem 3 and Corollary 4](companions/phase_degrees.pdf#page=3) give the sharp degree thresholds for density, $8m$ in general and $12m$ for algebraic integers. [Corollary 6](companions/phase_degrees.pdf#page=4) reduces the base identity to the degree condition for either one of the two smoothed products.

At conductors 9, 27 and 81, [Corollary 8 and Theorem 9](companions/phase_degrees.pdf#page=5) use the external logarithmic independence input (L). The complex identities at each conductor are equivalent to odd algebraic degrees for all reciprocal traces $T_j=Z_j+1/Z_j$ and a nonzero field trace for just one $T_j$. The real identities have a separate trace test without degree bounds. [Section 6](companions/phase_degrees.pdf#page=9) constructs arbitrarily close algebraic examples showing why the determinant and norm constraints with odd trace degrees alone are insufficient. Proving the arithmetic hypotheses for the analytic products remains open.

[Proposition 11](companions/phase_degrees.pdf#page=7) rules out the full size-eleven finite Fourier system of [Radchenko and Wheeler](https://arxiv.org/abs/2609.21892) for the base products. All values of a finite quantum dilogarithm at that size lie together in an extension of degree at most two over the maximal abelian extension of the rationals. The cubic squared modulus has degree twelve over that field. The finite checker tests all ten pairings and thirty eigenspaces.

```bash
python3 -B companions/verify_phase_degrees.py
python3 -IBO companions/verify_fourier_obstruction.py
python3 -IBO companions/verify_metric_rotations.py
```

## Sharp exponents for intersections of class fields

[Manuscript](companions/class_field_exponents.pdf) · [LaTeX source](companions/class_field_exponents.tex)

For distinct cyclic fields of prime degree over a fixed number field, consider [Kühne’s intersection group](https://arxiv.org/abs/1709.00998) for the last field and the compositum of the others. The draft determines the minimum number of fields that can give a character of a specified order. The last column requires a quotient that is a countable product of cyclic groups of that order.

| Fields and extensions used | Order | One character | Countable product |
| --- | --- | --- | --- |
| Cyclic of odd prime degree $p$, maximal abelian | $p^n$ | $3p^{n-1}-1$ | $3p^{n-1}$ |
| Quadratic, maximal abelian | $2^n$ | $2^{n+1}-2$ | $2^{n+1}-1$ |
| Quadratic CM, transfer fields | $2^m$ | $2^m-1$ | $2^m$ |

Here $n\ge1$ and $m\ge2$. [Sections 1 and 2](companions/class_field_exponents.pdf#page=1) give the general finite-image criterion and quadratic bounds. [Sections 3 and 4](companions/class_field_exponents.pdf#page=6) use common zeros of homogeneous forms for the odd-prime bound and finite groups to attain it. [Section 5](companions/class_field_exponents.pdf#page=8) proves that at the first threshold there is at most one independent character of the largest order, modulo those of lower order. The proofs await external review. The scripts use the Python standard library and check finite examples.

```bash
python3 -IBO companions/verify_kuhne_dependence.py
python3 -IBO companions/verify_prime_exponents.py
```

## Singular moduli from distinct imaginary quadratic fields

[Primitive elements and multiplicative independence of singular moduli](companions/cm_primitive_elements.pdf) · [LaTeX source](companions/cm_primitive_elements.tex)

[Theorem 1 and Corollary 2](companions/cm_primitive_elements.pdf#page=1) give one generator for any finite compositum of ring class fields from pairwise distinct imaginary quadratic fields. A signed sum of equal positive powers of the singular moduli recovers every input. Adding a square root of the negative squarefree radicand for each CM field recovers the full compositum over the rationals. For rational coefficients the sharp strict bound on the ratio of the largest to smallest absolute coefficient is $12690432/3560549$.

[Theorem 6](companions/cm_primitive_elements.pdf#page=6) classifies products of arbitrary nonzero integral powers of nonzero inputs. The only possible loss comes from eight discriminants and $\mathbf Q(\sqrt5)$. [Theorem 8](companions/cm_primitive_elements.pdf#page=8) proves multiplicative independence for nonrational singular moduli under the distinct-field hypothesis. This work concerns the imaginary quadratic case. It does not establish algebraicity for the cubic gamma products.

[Theorem 10](companions/cm_primitive_elements.pdf#page=10) allows several orders from the same CM field. Choose the principal singular moduli, omit zero and multiply any positive powers. Multiplying this product by an explicit sum of quadratic radicals gives an element whose conjugates form a basis over every intermediate field of the full compositum. The proof works for nonabelian Galois groups. The verifier checks 384 determinants for an $S_3\times C_2$ example.

The proof uses Fowler’s two-value theorems and the unconditional exceptional-discriminant alternative of Bilu, Gun and Tron. The Python checks use python-flint 0.9.0. PARI/GP independently checks the last eight ratios, the norm matrix and all 512 signed rank tests.

```bash
python3 -BO companions/verify_cm_sums.py
python3 -BO companions/verify_cm_elementary.py
python3 -BO companions/verify_cm_products.py
python3 -BO companions/verify_cm_normal.py
gp -fq -s 256M companions/verify_cm_independence.gp
```

## Rational products of three singular moduli

[Research draft](companions/cm_triples.pdf) · [LaTeX source](companions/cm_triples.tex)

[Theorem 1](companions/cm_triples.pdf#page=1) classifies $x^m y^n z^r \in \mathbf Q^\times$ for distinct nonzero singular moduli and arbitrary nonzero integral exponents. The sharp upper bound on the absolute discriminants is 907, attained by the cubic orbit of discriminant $-907$. The proof uses the companion above for the finite calculation on elementary orders.

[Table 1](companions/cm_triples.pdf#page=2) gives ten additional triples of discriminants beyond the three types suggested by [Bilu, Gun and Tron, p. 1074](https://msp.org/ant/2026/20-6/ant-v20-n6-p01-p.pdf#page=4). For example, the principal roots satisfy $j_{35}^4/(j_{75}j_{115})=671088640000/970299$, where $j_d$ has discriminant $-d$. This example is consistent with their proved bound.

[Corollary 2](companions/cm_triples.pdf#page=2) lists exactly five multiplicatively dependent triples up to permutation, all rational. [Proposition 10](companions/cm_triples.pdf#page=12) gives four eight-term dependencies up to conjugation among the 88 nonrational elementary orders through absolute discriminant 7392, allowing one root per order.

This is a computer-assisted proof awaiting external review. The Python checks use NumPy and python-flint 0.9.0. PARI/GP independently checks the two tables on page 2. Run these commands from the Paper 14 directory.

```bash
python3 -BO companions/verify_cm_products.py
python3 -BO companions/verify_cm_signed_kernels.py
python3 -BO companions/verify_cm_same_order.py
python3 -BO companions/verify_cm_duplicate.py
python3 -BO companions/verify_cm_mixed.py
python3 -BO companions/verify_cm_index_two.py
gp -fq -s 256M companions/verify_cm_triples.gp
```

## Compatible completely normal elements in all ray class fields

[Research draft](companions/ray_normal.pdf) · [LaTeX source](companions/ray_normal.tex)

[Theorem 1](companions/ray_normal.pdf#page=1) constructs generators for all signed ray class fields of a number field. Their traces agree in every finite abelian subextension. At each level the generators give normal bases over every intermediate field and are integral away from primes dividing the degree. [Section 6](companions/ray_normal.pdf#page=6) realizes all the labelled conjugates as matrix coefficients of one bounded holomorphic family.

[Lundström](https://arxiv.org/abs/2610.22247) already proved existence of compatible completely normal bases. The draft gives a quantitative construction. [Theorem 6](companions/ray_normal.pdf#page=7) gives a second system with self-duality in odd degree over the base. [Theorem 7](companions/ray_normal.pdf#page=8) gives uniform singular value bounds for arbitrary given finite Galois extensions. The nonabelian argument requires the fields as input.

The ray field rule uses a finite search for algebraic cocycles over the base field. The draft explains its relation to the [proposal of Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2612.02201v1). The search remains a limitation for Hilbert’s twelfth problem. The argument does not prove that the elliptic gamma products are algebraic.

[Examples](companions/ray_normal.pdf#page=9) include the signed conductor above 11 for the cubic of discriminant $-31$, a wrong-sign Frobenius test, a self-dual cubic basis and 63 principal minors in the nonabelian closure. These checks cover explicit examples. The full search bound is too large for practical enumeration. Use python-flint 0.9.0 and PARI/GP, checking the final PASS line.

```bash
python3 -BO companions/verify_ray_normal.py
gp -fq companions/verify_cubic_c2_twist.gp
```

## The dyadic obstruction to transfer of ray characters

[Research draft](companions/ray_transfers.pdf) · [LaTeX source](companions/ray_transfers.tex)

[Theorem 1](companions/ray_transfers.pdf#page=1) computes exactly which characters of exponent dividing $2^a$ come by transfer from $K(\mu_{2^a})$ after allowing quadratic corrections. There is one binary test per noncyclic dyadic decomposition group, with one relation if any such group is full. [Section 2](companions/ray_transfers.pdf#page=3) bounds the number of auxiliary primes independently of the exponent. The argument builds on the transfer construction of [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2612.02201v1).

[Section 4](companions/ray_transfers.pdf#page=5) gives tame examples over $\mathbf Q(\sqrt{-7})$ that require the extra dyadic level at every power of two from eight onwards. Run `gp -fq companions/verify_ray_transfers.gp` for the first five exponents and check the final PASS.

[Section 5](companions/ray_transfers.pdf#page=5) identifies corrected transfer with the zero class for $R$-equivalence, connecting the local tests to [Krashen and Neftin’s Brauer group formula](https://arxiv.org/abs/2502.15674). [Theorems 5 and 6](companions/ray_transfers.pdf#page=7) determine the smallest abelian group containing a given group in which one regular cover can realize all prescribed labels. The same inclusion can minimize both index and the number of quotient generators. [Corollary 7](companions/ray_transfers.pdf#page=8) gives the worst case for a fixed number of fibres. The labels use a common embedding and the induced fibres may be disconnected.

Run `python3 -IBO companions/verify_ray_families.py` to check the optimization on 1,350 flags and 272 profiles of test dimensions.

## Entire functions and compatible normal bases for signed ray class fields

[Research draft](companions/ray_kernel.pdf) · [LaTeX source](companions/ray_kernel.tex)

[Theorem 1](companions/ray_kernel.pdf#page=1) constructs a single entire function $H_K$ for each embedded number field. At every positive integer $m$ its value generates the ray field of $m\mathcal O_K$ with all real places included. The exponential type $\pi$ is sharp for these samples. [Theorem 6](companions/ray_kernel.pdf#page=5) gives trace compatibility and complete normality. [Theorem 8](companions/ray_kernel.pdf#page=7) recovers arbitrary signed ray orbits from ideal averages, including the Frobenius action and the reduction at common primes.

[Sections 8.4 and 9](companions/ray_kernel.pdf#page=11) give three inputs for the full signed level nine over the cubic of discriminant $-31$. The sample at nine generates a field of degree 54 over the rationals. The same absolute generation conclusion holds at every multiple of nine. Theorem 10 gives a general criterion for base fields with symmetric Galois group.

[Theorem 12 and Corollary 13](companions/ray_kernel.pdf#page=14) apply over every number field. For a density-one set of ideal moduli, every relative generator of the signed ray field generates it over the rationals. For integer arguments a fixed primitive multiplier from the base field suffices outside $O_{K,\varepsilon}(X/(\log X)^{1-\varepsilon})$ exceptions up to $X$. The multiplier can be omitted if the base has no nonidentity automorphism.

[Theorem 14](companions/ray_kernel.pdf#page=16) gives a choice of Fourier weights with a polynomial lower bound for the spacing of conjugates at every ray level. The proof uses a finite search at each step. [The finite test](companions/ray_kernel.pdf#page=18) takes the same five inputs as the signed level-27 calculation in the cubic tower paper and changes the generators. The minimum spacing over all 25,939 pairs in 46 quotients exceeds $2.309\cdot10^{-10}$. This example has its own weights.

The construction uses finite ray groups, cyclotomic inputs and interpolation of divisibility and residue tests. It draws on [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2612.02201v1). The explicit formula does not establish a reciprocity law for the elliptic gamma values in Paper 14. The algebraic and analytic proofs in the draft are separate from the example checks below.

Use python-flint 0.9.0 for the ball computations. Check the final PASS lines, including both PARI/GP runs.

```bash
python3 -IBO companions/verify_ray_kernel.py
python3 -IBO companions/verify_ray_means.py
python3 -BO companions/verify_cubic_c3_balls.py
python3 -BO companions/verify_cubic_ray_kernel.py
python3 -BO companions/verify_ray_spacing.py
gp -fq companions/verify_cubic_c3_twist.gp
gp -fq companions/verify_cubic_full.gp
```

## Finite local averages and a holomorphic division law for signed ray fields

[Research draft](companions/ray_averages.pdf) · [LaTeX source](companions/ray_averages.tex)

[Theorem 1](companions/ray_averages.pdf#page=1) gives a holomorphic function on a torus at every scale with positive real part. At one parameter value the samples give the compatible generators above. At another, averaging over all lifts of a division point implements arithmetic Frobenius or reduction at common primes. The proof builds on [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2612.02201v1). To get every label one uses the auxiliary ideal classes and signs. The averaging scale must work for all lifts.

[Sections 2–4](companions/ray_averages.pdf#page=2) compute the coefficients by finite translations and local unit averages. All factors use the same replacement at each nonunit coordinate. This also recovers the earlier entire function without supplying a conductor table. [Proposition 10](companions/ray_averages.pdf#page=9) bounds the required prefix in terms of the base discriminant, degree and modulus norm. The bound is large. The calculation still uses cyclotomic inputs, ideal arithmetic and lattice interpolation. Its simultaneous image can be as large as a full ray group. The identification with cubic elliptic gamma values remains open.

[Theorem 7](companions/ray_averages.pdf#page=7) gives a family of probability laws on lifts. Weight zero restricts to maximal denominators and weight one averages all lifts equally. [Theorem 8 and Corollary 9](companions/ray_averages.pdf#page=8) give a limitation for every positive weight $s$. For any nonconstant system satisfying the law, starting uniformly at a suitable level, the expected absolute value grows at least as fast as $(\log X)^s$ on adjoining primes of norm up to $X$ away from that level. A single character attains this rate. Different parameters give mutually singular probability laws.

[Section 8](companions/ray_averages.pdf#page=10) checks the finite averages, 80,640 ordinary and 164,352 weighted division identities and all 162 signed labels at level 27 over the discriminant $-31$ cubic. The theta check uses python-flint 0.9.0 for rigorous bounds on one quadratic mode. The other scripts need only the standard library.

```bash
python3 -IBO companions/verify_ray_averages.py
python3 -IBO companions/verify_division_law.py
python3 -IBO companions/verify_lift_weights.py
python3 -BO companions/verify_ray_theta.py
python3 -IBO companions/verify_cubic_means.py
```

## Ray class generators from two Eisenstein periods

[Ray class generators as periods of Eisenstein series](companions/ray_eisenstein.pdf) · [LaTeX source](companions/ray_eisenstein.tex)

[Theorems 1 and 2](companions/ray_eisenstein.pdf#page=1) recover each signed ray field from a boundary value or two compact horizontal averages at heights 1 and 2. A rational cusp selects one primitive pair. The period lattice imposes the conductor condition. These formulas dispense with the interpolation scale above. They retain the cyclotomic inputs and simultaneous Frobenius calculations. Field generation uses the earlier normal basis theorem.

[Proposition 5](companions/ray_eisenstein.pdf#page=4) gives the sharp uniform error scale as the heights tend to zero. [Corollary 6](companions/ray_eisenstein.pdf#page=5) explains why rational cusp coefficients of this kind require growing congruence levels. [Theorem 7](companions/ray_eisenstein.pdf#page=6) gives an analytic translation formula for arithmetic Frobenius outside a chosen prime and zero at denominators containing it.

The independent checks over the rationals include a nonreal character to distinguish the two Frobenius conventions. The finite translation tests are exact. The twenty two-height comparisons use analytic tail bounds and an empirical allowance for rounding.

```bash
python3 -IBO companions/verify_ray_eisenstein.py
```

## Testing cyclic resolvents by Frobenius

[A finite Frobenius test for cyclic resolvents and signed ray fields](companions/ray_power_zeta.pdf) · [LaTeX source](companions/ray_power_zeta.tex)

[Theorem 2](companions/ray_power_zeta.pdf#page=2) detects whether the conjugates of a specified root of an array in a cyclic group ring act by translation. One bounded lift of a power congruence recovers the translation at a good prime. For rejected arrays the passing primes split completely in a nontrivial metabelian extension. [Proposition 3 and Section 3](companions/ray_power_zeta.pdf#page=4) give finite certificates and a Dirichlet series interpretation. An order-eight counterexample explains why testing only norms congruent to one misses information.

[Lemma 5 and Theorem 6](companions/ray_power_zeta.pdf#page=6) give a stage bound for any signed conductor and supply a new choice of coefficients for the Eisenstein periods. The rule uses arithmetic in the base field and cyclic convolution. It searches large finite boxes, and the growing group rings still contain cyclotomic factors. There is no identification here with the conjectural gamma units.

The standard-library verifier checks the chosen branches and every invertible residue type at orders 2, 3, 4 and 8, including the real twists and the negative example.

```bash
python3 -IBO companions/verify_ray_power_zeta.py
```

## Transfer to a quartic field

[An integral transfer of relative units and ideal classes](companions/quartic_transfer.pdf) · [LaTeX source](companions/quartic_transfer.tex)

The quartic field has defining polynomial $x^4+2x^3-5x^2+5x-2$. [Theorem 1](companions/quartic_transfer.pdf#page=1) identifies the relative unit log lattices integrally at every level. [Corollary 4](companions/quartic_transfer.pdf#page=3) fixes both signs by reduction at 11 and gives an explicit base unit. [Theorem 7](companions/quartic_transfer.pdf#page=5) splits the relative ideal class groups, including the 2-primary part. [Theorem 8](companions/quartic_transfer.pdf#page=6) converts the cubic derivative vector into a cyclotomic one over the quartic field.

[Corollary 11](companions/quartic_transfer.pdf#page=7) and [Theorem 12](companions/quartic_transfer.pdf#page=8) give separate tests for exact absolute values and for complex phases at conductor 81. The latter uses three degree-nine polynomials over the conductor-nine layer. [Theorem 13](companions/quartic_transfer.pdf#page=9) reduces the phase question, given the absolute values, to whether a single quadratic extension occurs in the field of real coefficients of a reciprocal polynomial. [Corollary 14](companions/quartic_transfer.pdf#page=10) gives an equivalent exclusion of a specific splitting field when the coefficients are algebraic. These arithmetic tests remain open. The companions are manuscript proofs awaiting external review. The finite computations do not constitute a Lean formalization of these results.

[Theorem 15](companions/quartic_transfer.pdf#page=11) tests the sums of triples and of their reciprocals as the embeddings of one element of the preceding field at each step. The test allows absolute multiplicative heights above $10^{102}$. It requires neither predicted absolute values nor a transcendence conjecture. The trace conditions themselves are open. [Lemma 16](companions/quartic_transfer.pdf#page=13) proves a finiteness statement for odd tuples by logarithmic monodromy.

```bash
python3 -B companions/verify_quartic_transfer.py
python3 -B companions/verify_phase_obstruction.py
python3 -B companions/verify_paired_traces.py
```

The phase check covers 3,200 ordered pairs at conductors 1, 9, 27 and 81. It uses the stored conductor-81 log intervals. To recompute them from scratch, run `python3 -B src/verify_bcg_elliptic_gamma.py --workers 15 --skip-hecke` in a scratch copy first. Worker counts now share a fixed order of summation.

## Unramified extensions in a split ray class tower

[Unramified $p$-extensions above a split ray class tower](companions/split_ray_classes.pdf) · [LaTeX source](companions/split_ray_classes.tex)

For $J=\mathbf Q(\sqrt{-11})$, $K=\mathbf Q(\theta)$ with $\theta^3+\theta=1$, and $B=K(\sqrt{11/(2+\theta)})$, take $L=J,KJ$ or $BJ$. At each $d=3^n$ put $F_d=\mathbf Q(\zeta_{3d})^+$ and $w=(1+\sqrt{-11})/2$. [Theorem 1](companions/split_ray_classes.pdf#page=1) gives a cyclic 3-class group of order $d$ for $LF_d$. Its entire unramified pro-3 extension is generated by the real number

$$\alpha_d=j(3dw)+j(3d(w-6)/11).$$

The second term removes the extra quadratic extension carried by the first. [Corollary 6](companions/split_ray_classes.pdf#page=6) gives a single real generator for every intermediate field. [Section 5](companions/split_ray_classes.pdf#page=7) gives an independent proof of the class-number step.

[Theorem 2 and Corollaries 3–4](companions/split_ray_classes.pdf#page=2) give a finite criterion for vanishing of the unramified pro-$p$ group in a two-variable ray tower pulled back from an imaginary quadratic field. [Proposition 7](companions/split_ray_classes.pdf#page=7) exhibits two sextic fields where ordinary unit norm logs give identical data but a second trace distinguishes the outcomes. This construction is independent of the conjectural elliptic gamma identities.

[Theorem 8](companions/split_ray_classes.pdf#page=8) computes the full indices of two norm-compatible systems of units for the imaginary quadratic factor. [Corollary 9 and Proposition 10](companions/split_ray_classes.pdf#page=11) identify the norm limit at 3 and give an explicit integral generator at the first positive layer. The degree-18 field $KJF_3$ has class number six. This calculation uses a degree-nine class certificate, unit saturation and an analytic bound.

[Theorem 11](companions/split_ray_classes.pdf#page=12) gives an exterior square criterion for partially split primes. In an octic field with Galois closure of group $S_8$, the full 19-primary ray layers have trivial 19-class groups. The degree-$19^n$ cyclotomic layers have class groups with 19-primary part $(\mathbf Z/19^n)^2$. [Corollary 12](companions/split_ray_classes.pdf#page=14) computes the maximal unramified pro-19 group over almost every $\mathbf Z_{19}$-extension of this field and gives a correction for delayed ramification.

```bash
gp -fq -s 512M companions/verify_ray_classes.gp
gp -fq -s 256M companions/verify_ray_wedges.gp
python3 -BO companions/verify_ray_traces.py
python3 -BO companions/verify_split_unit.py
python3 -B companions/verify_rank81_index.py
```

PARI/GP certifies the class numbers and local data in the proof. Check the final PASS line and the absence of GP errors. Python with python-flint 0.9.0 recovers the integer trace polynomials at conductors 3, 9, 27 and 81. These checks cover finite inputs and examples. The uniform results are manuscript proofs awaiting review.

## Ray class towers from elliptic units

[Ray class towers of complex cubic fields from elliptic units and Kummer descent](companions/cubic_ray_tower.pdf) · [LaTeX source](companions/cubic_ray_tower.tex)

[Theorem 1](companions/cubic_ray_tower.pdf#page=1) gives a first-layer class-number test and explicit compatible traces for the maximal abelian pro-$p$ extension unramified outside an odd unramified prime $p$. [Proposition 3](companions/cubic_ray_tower.pdf#page=4) computes the exact relative unit index. [Theorem 8](companions/cubic_ray_tower.pdf#page=6) covers the entire ordinary and signed ray class fields at every power of three for the cubic field of discriminant $-31$. At modulus nine two explicit cyclic cubic polynomials suffice.

[Section 7](companions/cubic_ray_tower.pdf#page=7) shows how to prescribe a finite initial segment of the unit sequence and realize every compatible lift of its transferred character under the stated class group condition. For the cubic of discriminant $-31$ the second unit is $(1+\theta\zeta_9)/(1+\theta\zeta_9^{-1})$. Five inputs determine the [level-27 sample](companions/cubic_ray_tower.pdf#page=11) of the entire function above. It generates a degree-486 field over the rationals. The least distance between its 162 relative conjugates lies between $10^{-497}$ and $10^{-496}$.

This manuscript uses complex multiplication over the quadratic resolvent and Kummer radicals. The higher elliptic gamma phase identities remain open. The sample calculation uses python-flint 0.9.0. The independent PARI/GP checks cover class numbers, ray groups, explicit polynomials, transfer labels and a case where the hypothesis fails. Look for the final PASS lines and check for GP errors.

```bash
python3 -IBO companions/verify_cubic_twist.py
gp -fq -s 512M companions/verify_cubic_ray.gp
gp -fq companions/verify_cubic_norm.gp
python3 -BO companions/verify_cubic_sample27.py
```

## Elliptic units and all $\mathbf Z_p$-extensions

[Elliptic units and $\mathbf Z_p$-extensions of complex cubic fields](companions/cubic_characters.pdf) · [LaTeX source](companions/cubic_characters.tex)

For any complex cubic field and any prime, [Theorem 1](companions/cubic_characters.pdf#page=1) constructs the compositum of all $\mathbf Z_p$-extensions using one elliptic-unit radical per cyclotomic level. The [order formula](companions/cubic_characters.pdf#page=2) relates the radical at the real embedding to the order of the finite torsion in the maximal abelian pro-$p$ group unramified outside $p$. The proof treats [primes at least five](companions/cubic_characters.pdf#page=7), [two](companions/cubic_characters.pdf#page=9) and [three](companions/cubic_characters.pdf#page=11) separately. [Theorems 9–10](companions/cubic_characters.pdf#page=15) give a finite correction and an optimal depth within the specified family of radicals.

For the field of discriminant $-31$, [Theorem 12 and Proposition 13](companions/cubic_characters.pdf#page=18) treat all powers of two and mixed conductors $2^a3^b$. [Theorem 14](companions/cubic_characters.pdf#page=19) gives the polynomial for the cyclic octic. Together with $\sqrt{1+\theta}$ and $i$ it provides a minimal degree-32 correction to the two infinite ordinary towers for signed rays. Here $\theta^3+\theta=1$. The mixed correction stabilizes at modulus 48, and modulus 24 loses a factor of two.

The Python check recovers the octic from exact power sums. PARI/GP independently uses a resultant, checks the relative conductors and 108 signed and ordinary ray groups, and certifies the class-group and unit calculations in [Section 12](companions/cubic_characters.pdf#page=20). These checks do not verify the general Iwasawa-theoretic proof. Both new manuscripts are research drafts awaiting external review. They leave the original elliptic gamma conjecture open.

```bash
python3 -IBO companions/verify_cubic_twist.py
gp -fq -s 384M companions/verify_cubic_characters.gp
```

## Tame inertia and minimum degrees

[The least degree for prescribed tame inertia over complex cubic fields](companions/tame_transfer.pdf) · [LaTeX source](companions/tame_transfer.tex)

Allow ramification over $p$ and at infinity. [Theorem 6](companions/tame_transfer.pdf#page=5) gives a cyclotomic class group test and a radical at the minimum degree for odd $p$. [Theorems 7–8](companions/tame_transfer.pdf#page=7) compute minimum degrees from unit residues and give their distribution. [Theorem 9](companions/tame_transfer.pdf#page=10) constructs infinitely many complex cubic fields where inertia of order $p$ requires arbitrarily large degree, simultaneously for any prescribed finite set of rational primes. The checks compare 418 prime ideals against ray groups and verify an explicit case where inertia of order three first occurs in degree nine.

[Cyclic extensions from a single cubic unit](companions/cubic_unit_family.pdf) · [LaTeX source](companions/cubic_unit_family.tex)

In discriminant $-31$, [Theorem 1](companions/cubic_unit_family.pdf#page=2) gives independent fields from $\theta-\zeta_{p^n}$ even over the compositum of the $p$-ramified tower and the cyclotomic fields, starting at $n=3$ for two and $n=2$ for three. It accounts for the lower layers separately. [Proposition 2](companions/cubic_unit_family.pdf#page=3) gives a degree-16 example where restriction has no section. [Theorem 5](companions/cubic_unit_family.pdf#page=5) gives explicit sections using small powers of $\theta$ for odd primes subject to a local test. [Theorem 6](companions/cubic_unit_family.pdf#page=7) allows a varying integral argument at every prime.

These are draft proofs. The finite checks cover the stated arithmetic examples, norm recurrences and relative polynomials. They do not verify the general arguments or prove algebraicity of the conjectural elliptic gamma values. Run the scripts from this directory. Check for a final `PASS` line and no PARI errors in each GP run.

```bash
gp -fq -s 512M companions/verify_tame_torsion.gp
gp -fq -s 512M companions/tame_nine.gp
python3 -IBO companions/verify_cubic_unit_family.py
gp -fq -s 512M companions/tame_examples.gp
```

## Elliptic-unit derivatives and the full abelian extensions at two

[Abelian extensions of the cubic of discriminant $-31$ from derivatives of elliptic units](companions/tame_elliptic.pdf) · [LaTeX source](companions/tame_elliptic.tex)

For the real root of $\theta^3+\theta=1$, [Theorem 1](companions/tame_elliptic.pdf#page=1) and [Section 8](companions/tame_elliptic.pdf#page=12) give a construction of every abelian extension of $\mathbf Q(\theta)$ of degree a power of two. It uses Robert values over $\mathbf Q(\sqrt{-31})$, finite Hilbert 90 sums, cyclotomic fields, radicals and fixed fields. A second derivative supplies inertia when the first one fails. A modulus supported at just one of the two dyadic primes handles split primes congruent to three modulo four.

At three the same family misses a group of order three at each rational prime in a set of density $5/18$. [Proposition 8](companions/tame_elliptic.pdf#page=12) and [Section 9](companions/tame_elliptic.pdf#page=14) identify the smaller set where this prevents constructing an ordinary ray quotient of prime modulus. Its density is $581/8424$. These are limits of the specified construction.

[Section 5.1](companions/tame_elliptic.pdf#page=7) checks the initial units directly by Siegel products and certified unit bases. The Python script requires python-flint 0.9.0. PARI/GP checks the finite class and ray calculations, including 83 ordinary/signed pairs, 88 mixed comparisons and both auxiliary-prime examples. These scripts do not construct the higher derivative fields or verify the general proof. This research draft awaits independent external review. It leaves the elliptic gamma conjecture and Hilbert’s twelfth problem open.

```bash
python3 -BO companions/verify_robert_seeds.py
gp -fq -s 512M companions/verify_tame_elliptic.gp
```

## Completing the abelian pro-$3$ extension

[The abelian pro-$3$ extension of the cubic of discriminant $-31$ from elliptic units and Jacobi sums](companions/cubic_three_completion.pdf) · [LaTeX source](companions/cubic_three_completion.tex)

[Theorem 1](companions/cubic_three_completion.pdf#page=1) gives a construction of the missing order-three factors for the same cubic. [Section 3](companions/cubic_three_completion.pdf#page=5) uses a Frobenius sum at inert primes and gives an explicit rule for choosing the prime of the quadratic resolvent. At split primes and primes of type $(1,2)$, [Sections 5–6](companions/cubic_three_completion.pdf#page=9) match the valuations of an elliptic-unit derivative to those of a Jacobi sum before taking a cube root in a known field. The unit correction uses only the cyclotomic root and translates of a single elliptic unit.

Together with the previous companion, [Corollary 7](companions/cubic_three_completion.pdf#page=12) gives a finite prescription for the abelian extensions of degree $2^a3^b$ of this field. The result uses radicals and fixed fields. Algebraicity at the higher layers and the general twelfth problem remain open. This research draft awaits external review.

[Section 8](companions/cubic_three_completion.pdf#page=12) gives explicit cyclic nonics over the cubic at 97 and 1117 using prime generators. PARI/GP checks their conductors, discriminants and defining polynomials. The Python check uses python-flint 0.9.0 for the real trace, then tests both prime choices at all 71 eligible inert primes below 3,000, 234 Jacobi sums and the finite group ring calculations. These checks do not evaluate the general higher derivatives or formalize the proof in Lean.

```bash
python3 -BO companions/verify_cubic_three.py
gp -fq -s 512M companions/missing_nines.gp
```

## All abelian extensions of the cubic of discriminant $-31$

[Abelian extensions of the cubic of discriminant $-31$ from elliptic units and cyclotomic differences](companions/abelian_cubic.pdf) · [LaTeX source](companions/abelian_cubic.tex)

[Theorem 1 and Corollary 2](companions/abelian_cubic.pdf#page=1) give a construction at every prime $p\ge5$ and combine it with the two earlier companions at 2 and 3. The resulting radical construction covers every finite abelian extension of the field generated by the real root of $\theta^3+\theta=1$. It uses the character index calculation in [Section 6 of the earlier companion](companions/cubic_characters.pdf) and does not require the conjectural algebraicity of the cubic elliptic gamma values. This research draft awaits external review.

[Sections 4–5](companions/abelian_cubic.pdf#page=5) show how the first derivative can detect torsion and why at most two auxiliary primes suffice. [Section 6](companions/abelian_cubic.pdf#page=8) handles inert primes of order three modulo $p$ with a norm inequality and seven small cases. [Theorem 10](companions/abelian_cubic.pdf#page=10) gives the exact independent cyclic factors contributed by these differences. For $p\equiv2\bmod3$ with $p\ge5$ there are none.

The checks use python-flint 0.9.0, PARI/GP and a C++17 compiler with unsigned 128-bit integers. The extended Python run checks 5,567 pairs. The C++ scan tests both trace congruences through $10^9$. The proof handles possible simultaneous vanishing beyond the tested range. Neither computation verifies the general Euler system argument or supplies a solution of Hilbert’s twelfth problem by special values alone.

```bash
python3 -BO companions/verify_short_pairs.py
python3 -BO companions/verify_short_pairs.py --limit 65536
gp -fq -s 256M companions/cubic_p_rational.gp
g++ -O3 -std=c++17 companions/cubic_p_rational.cpp -o /tmp/cubic_p_rational
/tmp/cubic_p_rational
```

## Tame inertia over arbitrary number fields

[Tame inertia and the Northcott property over number fields](companions/tame_northcott.pdf) · [LaTeX source](companions/tame_northcott.tex)

[Theorem 1](companions/tame_northcott.pdf#page=1) constructs a split quotient of the abelian Galois group of any number field. Its cyclic coordinates have two-prime conductors. The extension has maximal tame abelian inertia at every finite place and finite local degrees. The section agrees with local reciprocity outside an arbitrarily sparse set of degree-one primes. [Proposition 3](companions/tame_northcott.pdf#page=3) characterizes when a single prime suffices with real splitting.

[Theorem 4](companions/tame_northcott.pdf#page=4) computes the Galois group of the normal closure over the rationals and gives a lower bound for heights at every new layer. In particular only finitely many elements have bounded height. Residue degrees can grow arbitrarily slowly, although each fixed integer divides them on a set of density one. [Section 5](companions/tame_northcott.pdf#page=6) constructs countably many independent realizations with the same bounds on their compositum.

[Theorem 8](companions/tame_northcott.pdf#page=7) gives normal bases and their trace duals for powers of the product of the ramified primes. [Proposition 9](companions/tame_northcott.pdf#page=9) identifies a subextension with compatible normal integral bases and a class group obstruction in the full tower. This construction selects a part of the abelian closure. It leaves the special-value problem open.

The Python check uses the standard library. The PARI/GP scripts check degree-seven and degree-eight fields over the cubic of discriminant $-31$, two one-prime cases, and a biquadratic nonfree example over $\mathbb Q(\sqrt{-5})$. Require the final PASS in each run. These finite checks accompany manuscript proofs awaiting external review.

```bash
python3 -IBO companions/verify_tame_section.py
gp -fq -s 512M companions/tame_pairs.gp
gp -fq -s 512M companions/tame_obstacle.gp
```

## Which fields can supply the Stark derivative?

[Which fields can supply a rank-one Artin factor?](companions/artin_rigidity.pdf) · [LaTeX source](companions/artin_rigidity.tex)

[Theorem 1](companions/artin_rigidity.pdf#page=1) classifies linear inductions from fields with at most one complex place that contain a given irreducible induction from a field with one complex place and symmetric Galois group. The alternative need not have the same degree. [Section 4](companions/artin_rigidity.pdf#page=3) distinguishes the classical equal-degree reflection group classification from the restrictions imposed by the full Galois action.

For the discriminant $-31$ tower, [Corollary 9](companions/artin_rigidity.pdf#page=7) shows that the quartic partner in the earlier transfer is forced in any expression for the Hecke function as a product of integer powers of cyclotomic Hecke functions of order at most one at zero. Its net exponent is one, even allowing changes to finitely many Euler factors. This constrains identities of functions. It does not exclude other identities of special values or prove the elliptic gamma conjecture.

[Theorem 10](companions/artin_rigidity.pdf#page=8) gives the classification over the maximal totally real subfield in relative degree at least three. [Theorem 11 and Proposition 12](companions/artin_rigidity.pdf#page=9) characterize infinite occurrence by the action of complex conjugations and give an example in relative degree two.

The standard-library check enumerates the three exceptional projective actions. PARI/GP checks ray characters can be prescribed at 1117, 607 and 1973. These finite computations accompany a manuscript proof awaiting external review.

```bash
python3 -IBO companions/verify_artin_rigidity.py
gp -fq -s 256M companions/artin_examples.gp
```

## Octahedral modular periods

[Octahedral periods and elliptic gamma metrics over complex cubic fields](companions/octahedral_periods.pdf) · [LaTeX source](companions/octahedral_periods.tex)

[Theorem 1 and Proposition 2](companions/octahedral_periods.pdf#page=2) express every positive layer of the discriminant $-31$ metric tower using one octahedral form of weight one and level $10{,}571$. The local factors at 11 and 31 explain exactly why the integral loses the constant term. The base unit supplies it. [Proposition 4](companions/octahedral_periods.pdf#page=5) gives two period formulas for odd noncyclotomic quadratic characters of arbitrary complex cubic fields with an even nonquadratic twist.

[Theorem 5](companions/octahedral_periods.pdf#page=6) computes the covolume relative to an integral lattice of products of unit logarithms. [Theorem 7](companions/octahedral_periods.pdf#page=8) shows that the 27 metric identities at conductor 81 are equivalent to membership of a multiple of the period vector in that lattice for some positive multiplier up to $10^{155}$. The membership and the separate complex phase identities remain open.

[Theorem 8](companions/octahedral_periods.pdf#page=9) proves that the real fields obtained by adjoining $\sqrt{341}$ to the real cyclotomic subfields of conductors 9 and 27 have class number one. At conductor 81 the corresponding relative class group quotient is either trivial or of prime order strictly between four million and $1.57\cdot10^{13}$. This is a separate quotient from the one for the cubic tower in the regulator companion.

The checks use python-flint 0.9.0, assertions enabled, and the saved gamma enclosures. They cover local arithmetic, the convolution, the numerical inequalities and 425,030 odd-prime relations at conductor 81. The period identities rely on the manuscript proof.

```bash
python3 -B companions/verify_octahedral_periods.py
python3 -B companions/verify_real_saturation.py
```

## Testing the conductor-nine metric with logarithms

[A test for the first cubic Stark derivative using products and quotients of logarithms](companions/logarithm_test.pdf) · [LaTeX source](companions/logarithm_test.tex)

[Theorem 1](companions/logarithm_test.pdf#page=2) extends the unconditional determinant test with multiplier up to $10^{305}$ to independent real parameters and specified denominators. [Theorems 2 and 3](companions/logarithm_test.pdf#page=2) and [Theorem 5](companions/logarithm_test.pdf#page=6) use the external logarithm statement (L). Under that input the exact metric identity follows from a formula for just one of the derivative, the rank-two leading term or the octahedral modular period in the stated algebra of logarithms, with multiplier up to $10^{150}$.

The logarithms may come from a nilpotent Galois extension of the normal closure followed by an extension of degree supported on primes other than $1\bmod 3$. For algebraicity alone, two period formulas together allow arbitrary positive algebraic arguments. Establishing these formulas remains open. The 768-bit verifier uses python-flint 0.9.0 to exclude five competing orientations by rational separation. It does not replay the proof of (L).

```bash
python3 -B companions/verify_logarithm_test.py
```

## A rank-two Rubin–Stark problem through conductor 81

[Cubic metrics and an integral rank-two Rubin–Stark problem](companions/rank_two.pdf) · [LaTeX source](companions/rank_two.tex)

[Theorem 4](companions/rank_two.pdf#page=8) proves that all 27 proposed absolute-value identities at conductor 81 are equivalent to Rubin’s integral Conjecture B′ for a specific cyclic extension of a sextic field. [Propositions 5 and 6](companions/rank_two.pdf#page=8) use one imaginary quadratic Stark unit to construct a single exterior product for all 26 nonconstant characters. The three auxiliary places lie over 57,395,629.

[Proposition 7](companions/rank_two.pdf#page=10) computes the integral index of the known factor in each primitive character space. [Section 7](companions/rank_two.pdf#page=13) proves that the converse still works after inverting 6 and allowing a common denominator up to $10^{153}$ in the simultaneous determinant test. [Lemma 8 and Proposition 9](companions/rank_two.pdf#page=14) give a smoothing argument in ordinary exterior powers and prove that the candidate is integral for every admissible auxiliary set at all three conductors. [Corollary 10](companions/rank_two.pdf#page=15) gives the simultaneous equivalence for all auxiliary sets. The regulator equality and the separate complex phase identities remain open.

[Theorem 12](companions/rank_two.pdf#page=17) and [Theorem 13](companions/rank_two.pdf#page=20) use the logarithmic independence statement (L) specified in Section 9. Under this input the full complex identities are equivalent to algebraicity of the coefficients of one trace polynomial with joint normal closure avoiding the splitting field of $X^4+2X^3-5X^2+5X-2$. There is no degree or height bound on these coefficients. This combines the phase test with the metric test. Proving the coefficient condition is still open. The Python check verifies the approximation at conductor 9 and all 22 lattice bounds used at conductors 27 and 81.

[Theorem 16](companions/rank_two.pdf#page=23) gives a separate test without (L). With explicit height and exponent bounds, identifying 1, 6 or 23 absolute values suffices at conductors 9, 27 or 81 respectively. At conductor 9 one power of a single absolute value may match the modulus of any unit of the degree-18 field, with exponent and logarithmic height at most $10^{14}$. [Proposition 17](companions/rank_two.pdf#page=24) gives the local dimension for every pattern of missing coordinates under the real determinant constraints. The finite checks cover 50,553 minors and six lattice bounds. Run the PARI/GP unit check separately for the unrestricted conductor-nine test.

[Theorem 1](companions/rank_two.pdf#page=2) gives an independent conductor-nine test with auxiliary norms 289, 433 and 433. Its bound of $10^{305}$ uses the modulus and real part of a single normalized Fourier coefficient.

The checks use python-flint 0.9.0. They verify the finite identities, conductor-nine interval, Hecke sums, lattice bounds and norm comparisons. The conductor-81 error and unit-index inputs have separate certificates in the period and regulator companions above.

```bash
python3 -B companions/verify_rank_two.py
python3 -B companions/verify_rank81_index.py
python3 -B companions/verify_metric_log_rigidity.py
python3 -B companions/verify_metric_samples.py
gp -fq companions/verify_metric_units.gp
```
