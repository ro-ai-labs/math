# Mathematical analysis of the Dickson–conic approach

**4 December 2026.** This note gives proofs about the current representation.
It does not claim an efficient algorithm for an arbitrary secp256k1 discrete
logarithm, a new published theorem, or formal Lean verification.

## 1. State the target precisely

Let `E/Fp` be `y²=x³+7`, let `G` generate a subgroup of order `n`, and let
`Q=[k]G`. The intended problem is to compute `k mod n` efficiently from the
public curve parameters, `G` and `Q`.

The present relation-finding construction is an intermediate problem:
find five points in a specified factor base whose sum is a target `R`.
Even an efficient solution to that intermediate problem would still need
an analysed relation-collection and linear-algebra procedure before it
constituted an efficient discrete-logarithm algorithm.

## 2. A direct transfer to the chosen norm-one torus is impossible

Let

\[
T=\{u\in\mathbb F_{p^2}^{\times}:u^{p+1}=1\}.
\]

The multiplicative group of the quadratic extension is cyclic of order
`p²−1`. Its subgroup `T` therefore has order `p+1`.

For secp256k1,

```text
p = 115792089237316195423570985008687907853269984665640564039457584007908834671663
n = 115792089237316195423570985008687907852837564279074904382605163141518161494337
p + 1 - n = 432420386565659656852420866390673177327
gcd(n, p + 1) = 1
gcd(n, p) = 1
```

These are the standard domain parameters; the gcd computations were also
performed directly with exact integer arithmetic. See the secp256k1 section
of [SEC 2: Recommended Elliptic Curve Domain Parameters](https://www.secg.org/SEC2-Ver-1.0.pdf).

**Proposition.** Every group homomorphism `phi:<G> -> T` is trivial.

**Proof.** Write `u=phi(G)`. Since `[n]G=O`, we have `u^n=1`. Since `u` is in
`T`, we have `u^(p+1)=1`. Bezout gives integers `a,b` with
`an+b(p+1)=1`, so

\[
u=u^{an+b(p+1)}=(u^n)^a(u^{p+1})^b=1.
\]

Thus `phi([k]G)=1` for every `k`. The same proof applies to every finite
direct power of this particular torus. QED.

Likewise every homomorphism `<G> -> (Fp,+)` is zero, because multiplication
by `n` is invertible in `Fp`.

This is a narrow, exact obstruction. It rules out transferring the group
law through the particular torus used to construct the Dickson fibers.
It does not prove that every nonlinear algorithm, another target group, or
an entirely different construction must fail.

The identity `D_d(u+u^-1)=u^d+u^-d` is still useful for describing coordinate
sets. It does not by itself turn an elliptic-curve sum into multiplication
in `T`. An efficient isomorphism `<G> -> (Z/nZ,+)` sending `G` to `1` would
solve the discrete-logarithm problem, but defining that isomorphism
abstractly is not an algorithm for evaluating it.

## 3. Why the conic formulation has four parameters

For a finite target `R=(r,y_R)`, consider

\[
f(X,Y)=a(X)+(sX+t)Y,
\]

\[
a(X)=X^3+a_2X^2+a_1X+a_0,
\qquad
a_0=y_R(sr+t)-r^3-a_2r^2-a_1r.
\]

The last equality imposes `f(-R)=0`. A function with pole order at most six
at the elliptic-curve identity belongs to `L(6O)`, a vector space of
dimension six with basis `1,x,y,x²,xy,x³`. Requiring a zero at `-R` is one
linear condition, and normalising the coefficient of `x³` removes the
scaling freedom. This leaves four parameters.

Equivalently, effective degree-five divisors with a fixed elliptic-curve
sum form a projective four-dimensional family; the monic conic chart is
an affine part of that family. The four-dimensional description is thus
expected geometry. It does not establish a lower computational complexity.

The divisor fact used here is that a degree-zero divisor on an elliptic
curve is principal exactly when its point sum is the identity. Functions
with the same divisor differ by a nonzero constant. References:
[Ben Lynn's divisor notes](https://crypto.stanford.edu/pbc/notes/elliptic/divisor.html)
and [Andrew Snowden's genus-one Riemann–Roch notes](https://websites.umich.edu/asnowden/teaching/2013/679/L02.html).

The monic quintic

\[
C(X)=\frac{a(X)^2-(X^3+7)(sX+t)^2}{X-r}
\]

describes the five remaining intersection coordinates. A simple root `x_i`
with `s x_i+t != 0` lifts to the signed point

\[
P_i=\left(x_i,-\frac{a(x_i)}{s x_i+t}\right).
\]

Under the distinct-root chart, the divisor identity ensures their sum is
`R`. This gives an exact representation of the relation-finding problem.

## 4. A compact scalar equation for actual curve-point membership

The raw membership polynomial is

\[
H(X)=\prod_j(D_d(X)-c_j).
\]

It is assumed split and squarefree over `Fp`. Some of its roots need not
lift to points on `E(Fp)`. Define the actual coordinate polynomial

\[
L_B(X)=\prod_{\substack{H(x)=0\\x^3+7\text{ is a nonzero square}}}(X-x).
\]

The previous successful tiny expanded solver used `L_B` explicitly. The
compact circuit uses `H` implicitly. The following gives an exact compact
way to expose the distinction without enumerating the roots of `H`.

### Proposition: quadratic-character trace

Assume:

1. `p>5` is prime.
2. `H` is split and squarefree over `Fp`.
3. No root of `H` annuls `g(X)=X³+7`.
4. `C` is a monic degree-five divisor of `H`.

Let

\[
A=\mathbb F_p[X]/(C),\qquad
V=g(X)^{(p-1)/2}\pmod C.
\]

Here `Tr_A/Fp(V)` means the trace of the linear map "multiply by V" on
the five-dimensional algebra `A`; `A` need not be a field. Then

\[
\boxed{C\mid L_B\quad\Longleftrightarrow\quad
\operatorname{Tr}_{A/\mathbb F_p}(V)=5.}
\]

### Proof

Since `C` divides a split squarefree polynomial, write
`C=prod_i(X-x_i)` with five distinct `x_i` in `Fp`. The Chinese remainder
theorem gives

\[
A\cong\mathbb F_p^5.
\]

Under this isomorphism, multiplication by `V` is diagonal with entries

\[
g(x_i)^{(p-1)/2}=\chi(g(x_i))\in\{1,-1\},
\]

by Euler's criterion. Suppose exactly `m` of the five values are nonsquares.
Then

\[
\operatorname{Tr}(V)=5-2m\quad\text{in }\mathbb F_p.
\]

Since `0<=m<=5<p`, this equals `5` if and only if `m=0`. That means all five
coordinates lift, which is exactly `C|L_B`. QED.

Euler's criterion and the quadratic character used in this proof are
standard; see Section 2.4 of
[Galbraith, Basic Algorithmic Number Theory](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch2.pdf).
This application is an exact refinement of our current formulation, not a
claim of priority for the underlying mathematics.

The nonzero-value assumption matters. It holds for a curve whose rational
point group has odd order, since a root of `x³+7` would give a rational point
of order two. All the curve fixtures used here satisfy that condition.

### Computing the trace without finding any roots

Write

\[
C=X^5+q_4X^4+q_3X^3+q_2X^2+q_1X+q_0,
\qquad
V=v_0+v_1X+\cdots+v_4X^4.
\]

Define the Newton sums

\[
S_0=5,\qquad
S_k=-kq_{5-k}-\sum_{j=1}^{k-1}q_{5-j}S_{k-j}
\quad(1\le k\le4).
\]

Then

\[
\boxed{\operatorname{Tr}(V)=\sum_{i=0}^4v_iS_i.}
\]

For example,

\[
S_1=-q_4,\quad S_2=q_4^2-2q_3,
\]

\[
S_3=-q_4^3+3q_4q_3-3q_2,
\]

\[
S_4=q_4^4-4q_4^2q_3+2q_3^2+4q_4q_2-4q_1.
\]

Repeated squaring computes `V` using `O(log p)` multiplications in the
degree-five quotient algebra, with five coefficients per residue. The
final trace requires only a fixed number of additional operations.
This is an evaluation-cost bound for supplied coefficients, not an
unknown-input solving bound.

### The refined equation system

The generic conic problem may therefore be expressed as

\[
\boxed{
\begin{aligned}
H(X)\bmod C_{a_2,a_1,s,t}(X)&=0,\\
\operatorname{Tr}\!\left((X^3+7)^{(p-1)/2}\bmod C_{a_2,a_1,s,t}\right)&=5.
\end{aligned}}
\]

The first line has five scalar coefficients; the second line is one scalar
equation. Both can be represented by compact arithmetic circuits.

The second line is redundant for valid conic solutions **over Fp** within
the existing nondegenerate chart. Its value is that it makes the rational
point-lifting condition explicit to algebraic elimination. It may remove
extension-field solutions when those exist. No solver-speed improvement
has been measured for this new condition.

## 5. A further exact consequence over the algebraic closure

Let `K` be the algebraic closure of `Fp`, and suppose conic parameters in
`K` satisfy the refined system, with `H(r)!=0` and the assumptions above.
Then all four parameters in fact belong to `Fp`.

**Proof.** Since `C|H`, its five simple roots lie in `Fp`. The trace
condition ensures `g(x_i)` is a square in `Fp` at each root. Also `b(x_i)`
cannot vanish: if it did, the norm would force `a(x_i)=0`, giving a repeated
root in `N=a²-gb²=(X-r)C`, contradicting squarefreeness and `C(r)!=0`.
Therefore `y_i=-a(x_i)/b(x_i)` is defined. It satisfies `y_i²=g(x_i)`, whose
two roots both lie in `Fp`. Thus all five signed points, as well as `-R`,
are rational over `Fp`.

The conic function has these six simple zeros and its only pole is `6O`.
Applying Frobenius to its coefficients preserves that divisor. Functions
with the same divisor differ by a constant. Both original and Frobenius
functions have monic `x³` coefficient, so that constant is one. All
coefficients are consequently fixed by Frobenius and lie in `Fp`. QED.

This statement concerns geometric solutions. It does not prove that the
polynomial ideal is radical, that elimination has low degree, or that a
small Gröbner basis can be found efficiently.

## 6. Executed finite-field checks for the trace proposition

The implementation `compact_solver_research/quadratic_character_trace.py`
uses quotient-ring exponentiation and Newton sums. Its reference classifier
uses the independently enumerated set `{y² mod p : y!=0}`. It performs no
unknown-parameter solve and no scalar recovery.

| Field | Raw roots | Actual lifting roots | Five-root subsets checked | Accepted |
|---|---:|---:|---:|---:|
| 823 | 8 | 5 | all 56 | 1 |
| 433 | 7 | 6 | all 21 | 6 |
| 8467 | 12 | 8 | all 792 | 56 |
| 131371 | 40 | 15 | 72 deterministic controls | 8 |

All **941** checks passed. In every case, the computed trace was exactly
`5−2m mod p`, and acceptance was equivalent to all five roots lifting.
These checks support the implementation; the general justification is the
proof above. No formal proof-assistant run was performed for this note.

## 7. What has and has not been solved

The compact circuit has now found unknown parameters on small fixtures;
the accompanying computational record contains every result. Its larger
bounded cases remain unresolved. The new quadratic-character condition
was proved and checked on known root subsets, but has not been evaluated
as an unknown-input solver enhancement.

The direct homomorphic torus shortcut is ruled out exactly. The conic
representation is a faithful nonlinear parametrisation. The additional
trace condition supplies an exact compact actual-point filter and makes
all geometric conic solutions rational under the stated assumptions.

What remains missing is an efficient method to find those parameters at
the intended scale, followed by an analysed complete discrete-logarithm
algorithm. No equation in this note constitutes a general efficient formula
for `k`.
