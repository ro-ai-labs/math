# Remaining mathematical connection: norm residuals to the elliptic group sum

**4 December 2026.** This is an exact mathematical specification and written proof for the next formalization step. It is not a newly compiled Lean result. The existing Codex results cover the trace, uniqueness, Newton, and incidence-based descent statements listed in the attached claim map.

Use C for the residual quintic (called `f` in Codex's final descent theorem), and F for the rational function a(x)+b(x)y on the curve.

## 1. Main theorem in the distinct-root setting

### Proposed name: `norm_residual_points_sum`

Let k be a field and let

\[
E:\ Y^2Z=X^3+7Z^3
\]

be its smooth projective curve, with identity O=[0:1:0]. For this specific equation require characteristic different from 2, 3, and 7; equivalently require its discriminant to be nonzero. In the intended finite-field application p > 5, additionally require p != 7.

Let

\[
a(X)=X^3+a_2X^2+a_1X+a_0,\qquad b(X)=b_1X+b_0
\]

have coefficients in k. Let Q_0=(r,s_0) be an affine k-point of E. Let C in k[X] be monic, split, squarefree, and of degree five. Choose an enumeration

\[
C(X)=\prod_{i=1}^{5}(X-x_i)
\]

with pairwise distinct x_i. Assume

\[
C(r)\ne0,
\tag{A}
\]

\[
a(r)+b(r)s_0=0,
\tag{B}
\]

\[
a(X)^2-(X^3+7)b(X)^2=(X-r)C(X).
\tag{C}
\]

Then:

1. b(r) != 0 and b(x_i) != 0 for every i.
2. The points

   \[
   P_i=\left(x_i,-\frac{a(x_i)}{b(x_i)}\right)
   \]

   are k-rational points of E, with abscissae distinct from one another and from r.
3. For F=a(x)+b(x)y in k(E),

   \[
   \boxed{\operatorname{div}(F)=[Q_0]+\sum_{i=1}^{5}[P_i]-6[O].}
   \]

4. In the elliptic-curve group,

   \[
   \boxed{\sum_{i=1}^{5}P_i=-Q_0.}
   \]

No nonzero-ordinate assumption is necessary for this theorem. It also needs no trace test: with a,b,C already over k, the displayed signed lifts are rational in k automatically. The trace and descent results are useful when the coefficients initially live in an extension and rationality over the prime field must be established.

### Sign convention for the intended target

To obtain P_1+...+P_5=R for R=(r,y_R), set

\[
Q_0=-R=(r,-y_R).
\]

The required incidence is

\[
a(r)-y_R b(r)=0.
\]

Thus a_0 = y_R(b_1r+b_0)-r^3-a_2r^2-a_1r, matching the existing parameterization. Passing through R instead would give residual sum -R. The norm equation alone only fixes an abscissa and loses the choice between the two signs.

If C also divides the factor-base polynomial H, each residual point satisfies H(x(P_i))=0. This elementary divisibility transfer supplies factor-base membership alongside the group-sum conclusion.

## 2. Proof

### Step 1: nonvanishing of the denominators

By (A), squarefreeness of C implies squarefreeness of N=(X-r)C. If z is any of its six roots and b(z)=0, equation (C) gives a(z)^2=0, so a(z)=0. Both a and b are divisible by X-z. Therefore (X-z)^2 divides a^2-(X^3+7)b^2=N, a contradiction.

This proves nonvanishing at all residual roots and at the anchor. It also excludes b identically zero in this distinct-root setting; such a norm would be a^2.

### Step 2: construct the signed incidences

For y_i=-a(x_i)/b(x_i), equation (C) evaluated at x_i gives

\[
y_i^2=\frac{a(x_i)^2}{b(x_i)^2}=x_i^3+7.
\]

The incidence a(x_i)+b(x_i)y_i=0 follows directly. Equation (B) gives the anchor incidence. All six points are distinct because their abscissae are distinct. Their ordinates are the ones selected by F, not arbitrary independently chosen square roots.

### Step 3: identify the pole divisor

On a smooth short-Weierstrass elliptic curve,

\[
\operatorname{ord}_{O}(x)=-2,\qquad
\operatorname{ord}_{O}(y)=-3.
\]

The monic x^3 term has order -6. Every other term in F has order at least -5, so it cannot cancel that leading pole. F has no poles on the affine curve. Its pole divisor is therefore exactly 6[O], and F is nonzero.

### Step 4: account for every zero and its multiplicity

A principal divisor has degree zero. Hence the zero divisor of F has degree six. Step 2 supplied six distinct rational zeros, each of multiplicity at least one. They exhaust the zero divisor and each has multiplicity exactly one. This proves the claimed divisor identity.

This degree argument also handles a zero-ordinate point without incorrectly treating x-r as a uniformizer there.

### Step 5: apply the group-sum criterion

On an elliptic curve, a degree-zero principal divisor has group sum O. Apply that fact to the displayed divisor:

\[
Q_0+\sum_iP_i-6O=O.
\]

Since O is the identity, the conclusion is sum_i P_i=-Q_0.

## 3. Recommended decomposition into formal lemmas

These are proposed project-local names, not claims about existing mathlib APIs.

1. **`squarefree_norm_root_b_ne_zero`:** a simple root z of N=a^2-gb^2 cannot be a zero of b. This is polynomial algebra only.
2. **`norm_root_signed_incidence`:** at such a root, y=-a(z)/b(z) satisfies y^2=g(z) and a(z)+b(z)y=0.
3. **`six_incident_points_divisor`:** on the smooth projective curve, a normalized F through six points with distinct abscissae has the stated divisor, using the exact order-six pole.
4. **`six_incident_points_sum_zero`:** derive the point sum from that divisor using the standard group/divisor-class correspondence.
5. **`norm_residual_points_sum`:** compose the algebraic and geometric lemmas, making the target sign explicit.

If the required divisor infrastructure is unavailable in the pinned mathlib project, the alternative is a fully justified proof using the existing elliptic group law, including its exceptional addition cases. A finite list of addition tests, an assumed divisor-to-sum axiom, or a six-point incidence hypothesis substituted for the requested norm construction would not complete this theorem.

## 4. Compose with the verified prime-field descent theorem

Suppose the normalized coefficients initially lie in an extension K/F_p, while C lies in F_p[X]. Write iota for the field embedding and assume the norm identity over K with map_iota(C), plus the signed rational anchor incidence.

Use the first two lemmas above to construct

\[
y_i=-a(\iota(x_i))/b(\iota(x_i)).
\]

The existing trace criterion supplies square roots of x_i^3+7 in F_p. `sqrt_mem_primeField` or the already packaged quintic theorem then shows that these particular y_i lie in the image of F_p. The six incidence equations are now proved for the given coefficient vector, so the existing descent theorem applies.

For a nonzero anchor ordinate, instantiate `quintic_conic_coefficients_descend`. For a zero-ordinate anchor, use `six_point_frobenius_descent`, which already permits it, and obtain the residual rational lifts from the trace theorem separately.

After descending coefficients, apply the geometric theorem over F_p. Equivalently, one can prove the group relation over K for the rational points and reflect it through the injective base-change map on curve points; coefficient descent is not logically necessary for that alternative route.

If C itself initially lies in K[X], one extra algebraic step is required: a monic divisor of a split squarefree base-field H is a product of some of H's base-field linear factors, and therefore comes from F_p[X]. Any trace condition originally evaluated over K also needs the corresponding scalar-extension compatibility before invoking the already proved base-field trace theorem.

## 5. Exceptional cases and the required treatment

| Case | What happens | Required treatment |
|---|---|---|
| Singular characteristic | For this model Delta=-16*27*49. In particular p=7 remains possible under p>5. | Require Delta nonzero before invoking the elliptic group law. The existing algebraic theorems remain valid under their own hypotheses. |
| Wrong anchor sign | F(R)=0 gives residual sum -R. | For the intended sum R, impose F(-R)=0. Norm and trace alone do not determine the sign. |
| b vanishes at a residual root | The norm forces a to vanish there too; a squared linear factor divides N. | Derive impossibility from squarefreeness before division. Outside that setting, account for the common factor and both branches in the zero divisor. |
| b identically zero | N=a^2; zeros generally occur as inverse pairs, with multiplicities. | Excluded by the main theorem's squarefree norm. A general theorem must retain the full divisor; y=-a/b is undefined. |
| C has repeated roots | Tangency, repeated points, or other intersection multiplicities may occur. | The main theorem excludes these. A general theorem must sum points with intersection multiplicities, not deduplicate roots. |
| C(r)=0 | A residual abscissa collides with the anchor; N has a repeated root at r. | Excluded by the main theorem. A general residual divisor removes exactly one occurrence of Q_0 and retains any remaining multiplicity or opposite point. |
| y=0, a point of order two | The x-map is ramified; x-x(P) has order two at P. | Do not assume a repeated norm root. The main divisor proof handles this if its other hypotheses hold. The current trace criterion excludes residual g=0 roots, and Codex's packaged quintic descent excludes a zero anchor only to conclude all six ordinates nonzero. |
| Arbitrary square-root sign choices | Rationality of both lifts does not make both choices satisfy F=0 or the intended sum. | Reconstruct the signed lift -a/b and prove incidence; do not pick signs independently from the trace test. |
| Anchor or desired summand O | There is no affine abscissa, and a monic cubic F has a pole at O. | Use a separate projective/divisor formulation or a lower-pole chart. Do not feed O into an affine formula. |
| Leading cubic coefficient vanishes | The function may have pole order below six. | Normalize only after proving the leading coefficient nonzero; otherwise use the actual pole divisor and account for any points at infinity. |
| Curve points only over an extension | The sum statement initially belongs to E(K). | Prove rationality or apply the verified trace/descent results before reporting a relation in E(F_p). |
| An intermediate sum is O or involves doubling | Affine chord-slope formulas can divide by zero. | Use the total group law or handle its branches explicitly. These intermediate events are not additional exclusions from the divisor theorem. |

### A two-torsion detail worth preserving

Let g=X^3+7, g(alpha)=0, b(alpha) nonzero, and a(alpha)=0. On the smooth curve, g'(alpha) is nonzero. Then

\[
N'(\alpha)=-g'(\alpha)b(\alpha)^2\ne0.
\]

Thus a zero-ordinate point can correspond to a simple norm root. It must not be conflated with the repeated-root cases. The six-distinct-zero/pole-degree proof above avoids a local-parameter error here.

## 6. General version with multiplicities

This is the appropriate extension if the relation search is intended to include repeated points, inverse pairs, or anchor collisions.

Keep E smooth and a monic cubic, deg b <= 1, so that F has pole divisor 6[O]. Work over an algebraic closure for geometric multiplicities. Let

\[
Z_F=\sum_{P\ne O}\operatorname{ord}_P(F)[P]
\]

be its effective degree-six zero divisor. For any affine zero Q_0 of F, remove one occurrence:

\[
D_{\mathrm{res}}=Z_F-[Q_0].
\]

Then D_res is effective of degree five and

\[
\boxed{\operatorname{sum}(D_{\mathrm{res}})=-Q_0.}
\]

If D_res is supported on rational points, this is a five-term rational relation with repetitions counted. The polynomial norm records the pushforward of this divisor under x. Explicitly, with r=x(Q_0) and C=N/(X-r), for every finite alpha,

\[
\operatorname{ord}_{X=\alpha}C
=\sum_{P:\,x(P)=\alpha}\operatorname{mult}_{D_{\mathrm{res}}}(P).
\]

This norm/pushforward identity must itself be proved if used in a formal generalization. In the distinct-root setting it reduces to the main theorem. With common factors, opposite points, or ramification, the polynomial multiplicity alone does not determine the distribution of zeros between the two points over an abscissa. F and the selected anchor provide that information.

The current distinct-abscissa solver and its UNSAT outcomes must not be described as covering this larger multiplicity-aware problem until that coverage is established.

## 7. Acceptance statement for the next handoff

The next completed result should explicitly conclude the elliptic group equation for the reconstructed points, under a nonsingularity hypothesis, from the norm factorization and signed anchor incidence. It should include the denominator proof and explain whether exceptional cases are excluded by hypotheses or covered using multiplicities.

The theorem establishes correctness of the relation representation. It does not assert existence of a solution for every target, provide an efficient parameter solver, or establish novelty.

This is a soundness statement for the guarded chart. An equivalence with every possible five-point relation additionally needs the converse/existence direction and coverage of the excluded charts and multiplicity cases.

## Primary mathematical references

- Ben Lynn, [Zeroes and Poles](https://crypto.stanford.edu/pbc/notes/elliptic/divisor.html): principal divisors, the point-sum criterion, the divisor of x-alpha, and the order-two case.
- Andrew Snowden, [Lecture 2: Elliptic curves](https://websites.umich.edu/asnowden/teaching/2013/679/L02.html): degree of a principal divisor, the pole-order spaces L(mO), the divisor-class interpretation of the group law, and the discriminant criterion.
- Stacks Project, [Tag 02RS, Principal divisors and pushforward](https://stacks.math.columbia.edu/tag/02RS): the divisor-of-norm pushforward formula used in the multiplicity-aware extension.

The norm-to-incidence and residual-divisor statements above are the precise project application of these standard facts. They are not claims of mathematical novelty or of new Lean verification.
