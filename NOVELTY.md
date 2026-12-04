# Novelty audit of the proposed mathematical deductions

Prepared 4 December 2026. Scope: the deductions in `ecc_mathematical_analysis.md`, with particular attention to the coprime-order obstruction, the conic chart, the quotient-algebra trace test, and Frobenius descent. This is a focused literature check, not a proof of priority or an exhaustive review.

## Assessment

**No claim of a previously unknown mathematical result is currently supported.** There are precise statements worth formalizing, but their proofs use standard group theory, Riemann–Roch, Euler's criterion, the Chinese remainder theorem, matrix trace, and descent by uniqueness. A new proof text, a new Lean formalization, and a new mathematical theorem are different claims. Lean can address correctness of the formal statement; it does not certify historical novelty or algorithmic advantage.

| Item | Responsible classification | Reason and scope |
|---|---|---|
| Every homomorphism between finite groups of coprime orders is trivial | Established standard theorem | This exact statement and proof occur as a worked exercise in Garrett's notes dated January 14, 2009. The torus application is a specialization after checking the relevant orders. |
| A normalized conic through one fixed elliptic-curve point has four free coefficients in the stated chart | Standard dimension count / explicit parametrization | On a genus-one curve, `dim L(6O)=6`; evaluation at a finite point imposes one nonzero linear condition; normalizing a nonzero leading coefficient removes one scale. The displayed chart also proves its own dimension directly by eliminating the constant coefficient. |
| Trace equal to the degree detects that all roots lift when the degree is less than the odd characteristic | Elementary corollary of classical ingredients | CRT diagonalizes multiplication, Euler's criterion gives signs, and a count of the negative signs proves the equivalence. No exact word-for-word predecessor was located in the focused searches; this does not establish novelty. |
| Quintic Newton sums / explicit trace formulas | Classical identities | These are polynomial coefficient/power-sum identities, not evidence of a new trace method. |
| Coefficients descend to the base field because the normalized function has a Frobenius-invariant divisor | Standard descent by uniqueness | Functions with the same divisor differ by a constant; normalization removes that constant; Frobenius-fixed coefficients lie in the base field. The geometric hypotheses proving divisor invariance still need a separate proof. |
| The complete conic–Dickson–quotient circuit | A construction / representation requiring evaluation | The specific packaging may be newly written, but neither a novelty claim nor a complexity improvement has been established. A compact encoding is not by itself a faster way to solve the encoded system. |

## A clean general statement for the trace result

Let `p` be an odd prime, `0 < r < p`, and let `C` be a monic polynomial of degree `r` with distinct roots `x_1,...,x_r` in `F_p`. Let `g` be a polynomial with `g(x_i) != 0` for every root. Set

\[
 A=\mathbf F_p[X]/(C),\qquad v=g^{(p-1)/2}\bmod C.
\]

Here `Tr_A/F_p(v)` means the trace of the **multiplication operator** `a -> va` on the finite-dimensional algebra `A`. This algebra need not be a field. Then

\[
 \operatorname{Tr}_{A/\mathbf F_p}(v)=r
 \quad\Longleftrightarrow\quad
 \text{every }g(x_i)\text{ is a nonzero square in }\mathbf F_p.
\]

Proof outline: CRT identifies `A` with `F_p^r`; multiplication by `v` becomes a diagonal map with entries `epsilon_i = g(x_i)^((p-1)/2)`. Euler's criterion makes each `epsilon_i` equal to `+1` or `-1`. If `m` entries equal `-1`, the trace is `r-2m`. Equality with `r` implies `p | m`, and `0 <= m <= r < p` forces `m=0`. The converse is immediate.

The bound `r < p` is substantive. For example, with `p=r=5`, five entries equal to `-1` have trace `-5=5=0` in `F_5`, producing a false positive. This example is a counterexample to dropping the bound from the general sign-trace lemma; it does not claim that every constrained elliptic-curve specialization realizes those entries. Nonvanishing of `g` at the roots is also substantive. Splitness and squarefreeness are needed for the stated product-of-copies-of-the-base-field argument.

For the proposed application, take `r=5` and `g=X^3+7`. A separate bridge must prove that the formal roots satisfy the curve/lifting conditions. The trace equality alone is not a theorem about discrete logarithms.

## Primary sources inspected

### 1. Coprime group orders: an exact pre-existing statement

Paul Garrett, *Abstract Algebra*, worked exercises, dated January 14, 2009, exercise 02.1.

https://www-users.cse.umn.edu/~garrett/m/algebra/exercises/s02.pdf

The exercise states the trivial-homomorphism result for finite groups of relatively prime orders. Its proof observes that the image order divides both group orders, so the image has order one. This directly settles novelty of the abstract obstruction. It does not by itself verify any numerical order or gcd used in the secp256k1 specialization.

### 2. Genus-one Riemann–Roch

Andrew Snowden, Math 679, *Lecture 2: Elliptic curves* (2013), section 1.

https://websites.umich.edu/asnowden/teaching/2013/679/L02.html

The notes state Riemann–Roch and the genus-one consequence `ell(D)=deg(D)` for positive degree. The four-dimensional normalized chart is an application of this theorem plus elementary linear algebra. The notes do not need to contain the exact same coefficient notation for this inference to be standard.

### 3. Euler's criterion

Steven D. Galbraith, *Mathematics of Public Key Cryptography*, author-maintained chapter 2, Theorem 2.4.3.

https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch2.pdf

The theorem explicitly includes Euler's criterion. The exponent in the proposed trace test is precisely the standard quadratic-character exponent.

### 4. Trace as multiplication-operator trace

The Stacks Project, *Trace and norm*, tag 0BIE.

https://stacks.math.columbia.edu/tag/0BIE

The source defines trace for a finite field extension as the matrix trace of multiplication and explains basis independence. The same definition applies to a finite-dimensional algebra. In a split product algebra, the multiplication matrix is diagonal in the product basis, so its trace is the sum of the components. That last specialization is elementary linear algebra; this source was not presented as an exact citation for the whole character-trace criterion.

### 5. Divisor uniqueness

Ben Lynn, *Elliptic Curves — Zeroes and Poles*.

https://crypto.stanford.edu/pbc/notes/elliptic/divisor.html

The notes give the degree-and-point-sum criterion for principal divisors and the fact that rational functions with a given divisor are unique up to a constant. This is the uniqueness ingredient in the descent argument. It does not automatically prove that a proposed polynomial system has the required divisor or has no extraneous components.

### 6. Frobenius and its fixed field

J.S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, finite-field section, Propositions 4.20 and 4.23.

https://www.jmilne.org/math/CourseNotes/FT.pdf

The notes state that the Galois group of a finite field over its prime field is generated by Frobenius, and establish that the elements fixed by `a -> a^p` are exactly the prime-field elements. Applied coefficientwise after normalized uniqueness, this gives the final descent step.

### 7. Related algorithmic mechanism: finite-field factorization

FLINT developer documentation by Fredrik Johansson, `gr_poly_factor_equal_deg`.

https://fredrikj.net/fdoc/html/gr_poly/gr_poly_factor_equal_deg.html

The documentation describes Cantor–Zassenhaus in the trace form of von zur Gathen and Shoup: arithmetic takes place in a polynomial quotient ring; an odd-field splitting step uses a quadratic-character exponent followed by a gcd. It cites:

- D.G. Cantor and H. Zassenhaus (1981), *A new algorithm for factoring polynomials over finite fields*, Mathematics of Computation 36, 587–592, DOI 10.1090/S0025-5718-1981-0606517-5.
- J. von zur Gathen and V. Shoup (1992), *Computing Frobenius maps and factoring polynomials*, Computational Complexity 2, 187–224, DOI 10.1007/BF01272074.

This is related prior use of quotient-ring arithmetic and quadratic characters, not an exact match to the proposed all-roots-good test. The Frobenius trace used in that factorization algorithm must not be conflated with the multiplication-operator trace used here. The original AMS PDF and DOI endpoint could not be retrieved in this check; only the primary developer documentation and its bibliography were inspected.

## Search limits and wording for the handoff

The search was focused on the exact ingredients and nearby algorithmic constructions. It was not a comprehensive search of MathSciNet, zbMATH, all elliptic-curve index-calculus papers, or all possible equivalent formulations. No exact same specialized conic-and-trace proposition surfaced in the searches. Failure to find it is not evidence that no proof existed.

Recommended description:

> We have a precise specialized corollary and a proposed formalization target. Its proof uses classical results. We have not established mathematical novelty, a new algorithmic complexity bound, or an efficient private-scalar recovery method. A successful Lean build would certify the exact theorem under its explicit hypotheses.

For the formalization report, distinguish proved theorems from hypotheses used as assumptions, verified finite computations from symbolic general proofs, and ordinary Lean kernel checking from additional trusted execution mechanisms. Do not label a result “Lean checked” until the actual source compiles in the pinned environment and the intended theorem's assumptions have been audited.
