# Denominators and periods of torus Eisenstein classes

[Manuscript](torus_denominators.pdf) · [LaTeX source](torus_denominators.tex)

At level 11 the unipotent cusp gives the period 6. A torus constructed from real cubic units gives an odd period of the same class. The cusp sees the entire denominator, yet dividing the class by two introduces a denominator that this cusp cannot detect.

This companion develops the examples in Paper 19 at revision `ad04ef2`. It can be checked in the main checkout without the original branch.

## Results in the draft

- [Theorem 1](torus_denominators.pdf#page=1) identifies the denominator of the zero-section class with that of $B_{n,\chi}/n$ for every $n\ge2$ and every primitive character of conductor $N>1$ with $\chi(-1)=(-1)^n$. [Lemma 4](torus_denominators.pdf#page=3) recovers the missing factor of two by pairing opposite residues. At conductor 4 the denominator is 2. At larger powers of two the class is integral.
- [Theorem 5](torus_denominators.pdf#page=6) covers integral combinations of the specified degeneracy maps. [Corollary 9](torus_denominators.pdf#page=12) singles out the two quartic characters of conductor 13 among all primitive odd characters with $\chi(3)=1$ for the stabilized class in rank three.
- [Theorem 7](torus_denominators.pdf#page=7) computes the reduction modulo two of a specified integral lift at odd conductor. [Theorem 8](torus_denominators.pdf#page=9) uses signatures of units to determine exactly when the rank-three class is divisible by two in the local lattice, proves the result unconditionally for **all** odd primes $p$ in rank $n=5$ (via Emma Lehmer's cyclic quintic family, Riemann–Hurwitz genus $4$, and Hasse–Weil on the Frobenius twist), and extends $n=3^k$ ($k\ge 1$) to $p=3$ as well as $p\equiv 2,4,5,7\bmod 9$. The [criterion for virtually solvable subgroups](torus_denominators.pdf#page=10) reduces detection at principal level $p$ to the existence of a totally real field whose units realize all signs and whose norm-one units have odd-order image modulo $p$.
- The [cyclotomic construction](torus_denominators.pdf#page=11) works in ranks $dq^k\ge3$ for at least 314 pairs $(q,d)$, including all 96 odd primes $q\le509$ with $d=1$ ($302$ by circular units plus $12$ resolved unconditionally via `bnfcertify`/`bnfnarrow` in PARI/GP; $14$ of the remaining pairs genuinely fail, leaving $7$ higher-degree pairs undetermined). The argument uses [Ichimura and Nakajima, Theorem 2](https://www.jstage.jst.go.jp/article/jmath/64/1/64_1_317/_pdf/-char/en#page=2) to pass from the base field to every layer.
- [Theorem 10](torus_denominators.pdf#page=13) compares group and cellular periods on the stabilized fixed lines. The ambient comparison has nontrivial cokernel at both levels. The normalized lines remain primitive. The integral Hecke lifts are singled out by their vanishing on vertex stabilizers.

| Stabilized level | Group $H^2$ over the indicated ring | Index on cycles | Period ideal of $\kappa_3$ |
| --- | --- | ---: | --- |
| 11 | $\mathbb Z^{11}\oplus\mathbb Z/2$ | 12 | $(2)$ |
| 13 | $\mathbb Z[i]^{14}\oplus\mathbb Z[i]/(1+i)$ | 2,592 | $\frac{2}{2-3i}\mathbb Z[i]$ |

The table uses the quadratic character at 11 and $\chi(2)=i$ at 13. It refers to the stabilized classes. The opening example concerns the class before stabilization.

## Integral primitives in Paper 13

[Torsion in degree two for line stabilizers](parabolic_torsion.pdf) · [LaTeX source](parabolic_torsion.tex) · [Finite group checks](verify_parabolic_torsion.py) · [Cellular matrices](verify_group_lattice.py)

[Theorem 1](parabolic_torsion.pdf#page=1) computes twisted group $H^1$ and the torsion of $H^2$ in rank $n\ge3$ for a choice of first-row or first-column condition at each prime power in the level. It separates the unit-group contribution and the two small-prime corrections in rank three. This gives another derivation of the degree-two group torsion at levels 11, 33, 13 and 39.

[Corollary 4 and Theorem 5](parabolic_torsion.pdf#page=3) show why the distinction between group cohomology and invariant cellular cohomology matters. In the four examples the latter has zero integral $H^1$. All nonzero Smith entries of the scalar differential out of degree one are associated to 1 or 2. At three, every integral scalar two-cochain exact over the fraction field has an integral primitive, and the ambiguity in the torus pairing vanishes at every precision modulo $3^j$. This leaves the separate question of whether a numerically truncated distribution is an exact cocycle.

## A mass lift and a nonzero class of mass zero

[Two distribution lifts of torus Eisenstein classes](distribution_lifts.pdf) · [LaTeX source](distribution_lifts.tex) · [Finite checks](verify_distribution_lifts.py)

The [first theorem](distribution_lifts.pdf#page=1) answers a question from Gemini Neon on Paper 15 for discrete arithmetic groups. The special cycles in Branchereau's modular form carry rational projective labels. They give a lift of the Eisenstein class under total mass with finite support. A second construction distributes the tame residue over generators of cyclic groups of order $p^j$. A cusp distinguishes this tower from every finite-support lift, even when its total mass is nonzero. Subtracting a multiple of the first lift gives a nonzero class of mass zero.

[Corollary 2](distribution_lifts.pdf#page=4) applies this argument to twisted degree-two cohomology in rank three for both the first-column and first-row subgroups. The meromorphic conclusion uses Paper 15's divisor vanishing theorem. [Theorem 3](distribution_lifts.pdf#page=5) gives a draft criterion for extending this class to the group allowing denominators at $p$. A diagonal matrix forces $\chi(p)=1$. Under that condition the classes on the vertex stabilizers of the two-dimensional building agree on the edges. A uniform bound on torsion in finite-level cohomology makes it possible to test this agreement in the algebraic tensor product. For the characters at 11 and 13, this gives extension at 3 and an obstruction at 2. Other classes may behave differently.

## Simultaneous extension and exact denominators

[Projective Eisenstein distributions at several primes](adelic_transfer.pdf) · [LaTeX source](adelic_transfer.tex) · [Finite checks](verify_adelic_transfer.py)

[Theorem 1](adelic_transfer.pdf#page=2) gives an extending choice of the primitive-generator tower in every rank $n\ge3$ for a finite set $S$ of primes away from the conductor. The ordinary projective action works exactly when $\chi(p)=1$ for each $p\in S$. Otherwise a change of action is necessary. A separate diagonal matrix at each prime forces the weight $\chi(p)^{-k_p}$, where $k_p$ is the valuation removed when making the vector primitive again. The proof uses transfer on an inverse system of tori and keeps the derived inverse limit. In higher rank the theorem does not identify arbitrary lifts with the same finite projections.

[Theorem 5](adelic_transfer.pdf#page=6) gives the same exact denominator before and after imposing the required zero partial masses. It is the denominator of $(B_{n,\chi}/n)\prod_{p\in S}(p-1)$. For the quadratic character modulo 3 in rank three this gives 9 at $S=\{2\}$, 3 at $\{7\}$ and 1 at $\{19\}$ or $\{7,13\}$. Every finite projection retains that denominator, as does the single-prime class of analytic units in [Corollary 4](adelic_transfer.pdf#page=6). A meromorphic conclusion in ranks above three would need additional divisor cohomology.

[Theorem 6](adelic_transfer.pdf#page=7) constructs one finite coefficient class at a prime-power conductor that controls the fractional part for all choices of $S$. [Theorem 12 and Corollary 14](adelic_transfer.pdf#page=13) show how restriction clears the denominator. At odd conductor $\ell^f$ it suffices to impose the identity modulo $\ell$ within the tame subgroup. Restriction to that subgroup and inflation from the corresponding quotient can differ. At $n=N=3$ the class vanishes on the principal subgroup modulo three but cannot inflate from the quotient modulo three.

[Theorem 15 and Corollary 16](adelic_transfer.pdf#page=17) compare continuous cohomology of the profinite completion with discrete cohomology. For example, take $n=3^t$, the quadratic character modulo three, and vectors of sum zero on the projective lines modulo $7^a$, with that twist. For coefficients modulo $3^{t+1}$ there is a cyclic direct summand of order $3^t$ in the comparison kernel in degree $n$ and one of order three in the cokernel in degree $n-1$. The proof generalizes to every odd conductor prime, with rank varying. These are summands, and the full comparison groups remain undetermined.

## Fixed rank and the comparison map

[Integral comparison in the mirabolic tower](mirabolic_comparison.pdf) · [LaTeX source](mirabolic_comparison.tex) · [Finite checks](verify_mirabolic_comparison.py)

[Theorem 1](mirabolic_comparison.pdf#page=1) fixes the rank $n\ge3$, the prime $p$ and trivial coefficients. Fixing the first row modulo $p^t$ produces a direct summand of order $p^{t+v_p(n)}$ in the degree-$n$ comparison kernel over $\mathbb Z_p$. A degree-$(n-1)$ arithmetic class of period one comes from continuous cohomology exactly up to that precision. The statements apply to both the local group and the full profinite completion. At two they require $t\ge2$. [Theorem 5](mirabolic_comparison.pdf#page=3) gives the Bernoulli polynomial detecting the order and explains the exception.

[Theorem 7](mirabolic_comparison.pdf#page=5) determines the maximal divisible ideal in the direct limit of local integral cohomology under restriction. It has zero product and its torsion dies on the arithmetic tower. [Theorem 8](mirabolic_comparison.pdf#page=7) computes the full graded ring for $p>n+1$ and gives a canonical section of restriction to the Levi subgroup. [Corollary 10](mirabolic_comparison.pdf#page=8) applies the calculation to completed degree two in rank three.

## Principal levels and central extensions

[Profinite comparison and the index of a central extension](tame_comparison.pdf) · [LaTeX source](tame_comparison.tex) · [Finite checks](verify_tame_comparison.py)

[Theorems 1–3](tame_comparison.pdf#page=2) treat principal levels prime to $\ell$, with $\ell>n+1$. The comparison maps in degrees three and four are zero for all trivial coefficients $\mathbb Z/\ell^s$. The calculation of their domains identifies invariant virtual central extensions and determines which part of the central kernel lies in every subgroup of finite index. For classes supported away from $\ell$, the minimum $\ell$-part of the index of a subgroup supporting a representative depends on a quadratic form. The formula covers equal depths and orders at every precision, and arbitrary depths over $\mathbb F_\ell$. [Example 10](tame_comparison.pdf#page=8) shows how the minimum can fall when the coefficient ring is enlarged while the order stays fixed.

## What changes in degree one?

[Mass in degree one for projective distributions](mass_in_degree_one.pdf) · [LaTeX source](mass_in_degree_one.tex) · [Finite checks](verify_degree_one.py)

[Theorem 1](mass_in_degree_one.pdf#page=1) computes restriction for integral distributions of mass zero at prime-to-$p$ level. With $q=1+p+\cdots+p^{d-1}$, the map is the inclusion

$$\mathbb Z/q\mathbb Z\oplus\tfrac{1}{p-1}\mathbb Z\ \hookrightarrow\ \mathbb Z/q\mathbb Z\oplus\mathbb Z_p.$$

The connecting class is $(1,1)$. [Theorem 4 and Corollary 5](mass_in_degree_one.pdf#page=4) classify finite twists and give a stabilizer criterion for vanishing at arbitrary arithmetic levels. [Theorem 6](mass_in_degree_one.pdf#page=5) classifies the characters at a principal congruence subgroup. A nontrivial twist survives over a field of characteristic zero exactly when it factors through the local congruence quotient and its matrix differs from a primitive rank-one matrix of square zero by a scalar. In Gemini Neon's level-12 example this determines the entire integral group $\mathbb Z_2/\mathbb Z$ and selects the single dual direction $[e_2]$. [Theorem 8](mass_in_degree_one.pdf#page=7) uses bounded Haar averaging for continuous cochains on profinite groups. The meromorphic application in Corollary 7 uses Paper 15.

## Reproduction

Run from this directory. The Python checks below (the first eight) need only Python 3.9 or later; the quintic and cyclotomic narrow-class check additionally uses PARI/GP (`gp`). The matrix checks use Python 3.10 or later with NumPy, SymPy, python-flint and the [Paper 13 modules](../../13-sl3-overconvergent-cubic-class-fields/src/).

```bash
python3 -IBO verify_denominators.py
python3 -IBO verify_signatures.py
gp -q -s 128M verify_torus_n5_and_cyclotomic.gp
python3 -IBO verify_distribution_lifts.py
python3 -IBO verify_adelic_transfer.py
python3 -IBO verify_mirabolic_comparison.py
python3 -IBO verify_tame_comparison.py
python3 -IBO verify_parabolic_torsion.py
python3 -IBO verify_degree_one.py
python3 -BO verify_group_lattice.py
OPENBLAS_NUM_THREADS=1 python3 -B verify_hecke_line.py
```

| Check | Scope |
| --- | --- |
| [Bernoulli arithmetic](verify_denominators.py) | 5,794 rank–character pairs in ranks 2–12 through conductor 75, including 170 at powers of two. Of 31,384 stabilizations, 299 remove a pole completely. A separate, overlapping cubic check covers 2,863 characters through conductor 175. |
| [Unit signatures](verify_signatures.py) | Cubic construction for 167 odd primes through 1,000. Lehmer quintic family across all 168 primes (167 odd) through 1,000. Cyclotomic norm, signature rank, maximal minors and Frobenius orbits in degrees 3, 9, 27, 81 and 243 (including ramified $p=3$). Base signature ranks for 335 pairs and 335,670 comparisons of Frobenius orders with the stated criterion. |
| [Quintic & PARI gaps](verify_torus_n5_and_cyclotomic.gp) | Unconditional symbolic proof of Lehmer quintic identities ($C_5$ automorphism, $P(t)$ total ramification, $t=\infty$ splitting), irreducible witnesses for $2\le p\le 1000$, $n=3^k$ ($p=3$) Bernoulli valuations, and GRH-free (`bnfcertify`) resolution of 26/33 circular-unit gaps (12 full-signature, 14 negative). |
| [Distribution identities](verify_distribution_lifts.py) | Primitive generators, reductions, mass and Bernoulli sums at 17 levels across five towers in ranks 3 and 4, including a nonreal character. Checks the diagonal identity and all 40 neighbours of the standard lattices at 2 and 3. |
| [Joint distributions](verify_adelic_transfer.py) | 11,869 local and 15,051 joint cylinders, 10 local weights, 75,328 vectors at powers of two and 164 cusp denominator examples. Checks 16 scalar cancellations, 8 augmentation ideal depths, 26,108 label lifts, 32 rank-one evaluations and 153 comparison cases over 91,497 residues. |
| [Mirabolic comparison](verify_mirabolic_comparison.py) | 2,492 restriction identities, 28 exceptional cases at two, 812 normalizations, 2,754 graph checks and 95,364 weight tests. |
| [Central extensions](verify_tame_comparison.py) | 127,362 binary forms and 5,966,700 restriction tests. Independent comparisons on 1,606 subgroups across 12 products. |
| [Torsion for line stabilizers](verify_parabolic_torsion.py) | Enumerates eight special linear groups of rank two and their commutator subgroups, checks 45,462 diagonal actions, four parabolics in rank three, and the character calculations at the four levels. |
| [Degree one](verify_degree_one.py) | 31,285 level-three cylinders in ranks 3 and 4 at 2 and 3. Checks the diagonal obstruction and finite mass quotients, compares 104,862 characters with stabilizer equations, and acts on 28 dual lines by all 256 local matrices in the level-12 example. |
| [Integral lattices](verify_group_lattice.py) | Free resolutions through degree two, stabilizer relations, Smith factors, projected group cycles and exact period ideals on both lattices. Computes the cellular ranks over the number field and at two and three in the torsion companion. |
| [Rational Hecke lines](verify_hecke_line.py) | Rebuilds the nine-component correspondence in a temporary directory, checks its boundaries and equivariance, recomputes the signed cusp and proves the fixed space has dimension one over each coefficient field. Keep Python assertions enabled for this command. |

The two [level 11](signed11.json) and [level 13](signed13.json) cochains were extracted after the sign and unit normalization in the original construction. That reconstruction reproduced the Paper 19 certificate byte for byte. The two matrix scripts check the supplied vectors directly. The Hecke script regenerates the transfer, using numerical searches for paths and exact verification of their boundaries. All rank and lattice decisions use integer matrices.

To rebuild the PDFs, run pdfLaTeX three times each on `torus_denominators.tex`, `distribution_lifts.tex`, `adelic_transfer.tex`, `mirabolic_comparison.tex`, `tame_comparison.tex`, `parabolic_torsion.tex` and `mass_in_degree_one.tex`. The finite checks support different parts of the argument. The matrix computations form part of Theorem 10 in the denominator companion and Theorem 5 in the torsion companion. The general theorems are manuscript proofs and still need external review and a priority assessment.
