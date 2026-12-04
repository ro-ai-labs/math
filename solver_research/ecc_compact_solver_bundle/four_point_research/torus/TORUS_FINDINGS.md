# Norm-one torus factor-base construction for the secp256k1 field

This is an exact coordinate-membership construction and parameter check. It is not a map preserving the secp256k1 group law, a relation-finding algorithm, or a private-scalar recovery result. The Dickson identities and torus parametrization used here are standard constructions; no novelty is claimed.

## Complete factorization of p+1

For `p = 2^256 - 2^32 - 977`,

```
p+1 = 2^4
    * 7322137
    * 45422601869677
    * 21759506893163426790183529804034058295931507131047955271.
```

FLINT 0.9.0 `fmpz.is_prime()` returned true for each listed factor, and their product equals `p+1` exactly. The last prime has 184 bits. The factor `45422601869677` was obtained as a search hint from https://www.preprints.org/manuscript/202611.2900 and then independently checked; none of that preprint's other claims is needed here.

The largest divisor excluding the 184-bit prime is

```
5321448220579698235984 = 16 * 7322137 * 45422601869677
                     approximately 2^72.1723089181.
```

Calling this divisor "smooth" requires a stated bound: its largest prime factor has 46 bits. Below a prime-factor bound of `2^40`, the maximum divisor is only `16*7322137 = 117154192`, approximately `2^26.8038`.

There is a divisor gap between

```
m = 16*45422601869677 = 726761629914832  (2^49.3684755815)
```

and

```
7322137*45422601869677 = 332590513786231139749  (2^68.1723089181).
```

Neither a divisor near `2^51.2` nor one near `2^64` exists. A controlled union of fibers can fill the coordinate-set size gap without requiring such an intermediate divisor.

## Exact fiber construction

Because `p=3 mod4`, work in `Fp[i]` with `i^2=-1`. Define the norm-one torus

\[
T=\{t\in\mathbb F_{p^2}^{*}:t^{p+1}=1\}.
\]

It is cyclic of order `p+1`. For `t` in this torus, `t^p=t^{-1}`, and

\[
x=t+t^{-1}\in\mathbb F_p.
\]

The Dickson polynomials with parameter one satisfy

\[
D_0(x)=2,\quad D_1(x)=x,\quad
D_j(x)=xD_{j-1}(x)-D_{j-2}(x),
\]

and consequently

\[
D_m(t+t^{-1})=t^m+t^{-m},\qquad
D_{ab}=D_a\circ D_b.
\]

Choose `m|p+1`, a torus element `t0`, and set

\[
a=t_0^m,\qquad c=a+a^{-1},\qquad c\ne\pm2.
\]

Then `D_m(X)-c` has **exactly m distinct roots, all in Fp**.

Proof: the equation on the torus is `t^m=a` or `t^m=a^{-1}`. Each has exactly `m` roots in `T`, since `a` was explicitly chosen in the m-th power image and all m-th roots of unity lie in `T`. The two sets are disjoint because `a!=a^{-1}`. Inversion pairs one root from each set and identifies exactly those pairs under `t -> t+t^{-1}`. Therefore there are `m` distinct trace values. They are in `Fp`, and exhaust the roots of the degree-m polynomial.

**The condition `c!=±2` alone is insufficient.** For an arbitrary norm-one trace `c=a+a^{-1}`, the element `a` may fail to lie in the m-th power image. The executable check includes small-field examples with noncritical norm-one traces but zero `Fp` roots. The constructed `c` values avoid this issue by definition.

## Concrete construction on the actual 256-bit field

Use the rational parametrization

\[
t(s)=\frac{s+i}{s-i}
=\left(\frac{s^2-1}{s^2+1},\frac{2s}{s^2+1}\right).
\]

Its denominator never vanishes in `Fp`. The script selects distinct generic fibers from parameters

```
s = 2, 4, 5, 6, 7, 8, 9, 10, 11, 12.
```

All ten exact constants `c_i=D_m(trace(t(s_i)))`, their torus representatives, and sampled point witnesses are in `torus_parameter_results.json`. The first four constants are unchanged from the initial four-fiber run.

The script constructs

\[
\zeta=t(2)^{(p+1)/m}
\]

and verifies its order is exactly `m` by checking `zeta^m=1` and `zeta^(m/q)!=1` for the two prime divisors `q=2,45422601869677`.

Uniform exponents `j` in `[0,m)` then produce uniformly sampled roots within a fiber:

\[
x_j=\operatorname{Tr}(t(s_i)\zeta^j).
\]

In the recorded run, all **640** sampled roots passed exact checks of their norm, Frobenius conjugacy, m-th power, and Dickson membership. Of those roots, **340** admitted square roots of `x^3+7` in `Fp`. This supplies **680 distinct actual curve points**, including both signs. The per-fiber lift counts were `33,40,25,34,31,38,35,29,32,43`, out of 64 each.

This sample balance is evidence about the sample, not a proof of the full factor-base cardinality.

## Coordinate-root counts versus actual curve-point counts

For k distinct fibers, their union has exactly `r=k*m` coordinate roots. Define the actual curve factor base by

\[
\mathcal B=\{(x,y)\in E(\mathbb F_p):
\prod_{i=1}^{k}(D_m(x)-c_i)=0\}.
\]

Each coordinate gives zero or two curve points here. Thus `|B|<=2r` rigorously. The common estimate `|B| approximately r` assumes balanced quadratic residuosity across the root set; it has not been proved for this particular full-size set.

| Fibers | Exact coordinate roots r | Rigorous upper bound on curve points | Verified curve points from samples |
|---:|---:|---:|---:|
| 4 | 2,907,046,519,659,328 | 5,814,093,039,318,656 | 264 |
| 10 | 7,267,616,299,148,320 | 14,535,232,598,296,640 | 680 |

For generic unordered m-summand relations, the heuristic one-relation scale is `(m!*n)^(1/m)`, not merely `n^(1/m)`.

| Target | Number of degree-m fibers needed to reach that coordinate count |
|---|---:|
| `n^(1/4)` | 25,383 |
| `(24*n)^(1/4)` | 56,180 |
| `n^(1/5)` | 4 |
| `(120*n)^(1/5)` | 10 |

If the actual curve-point count balances near `r`, and if sums behave sufficiently randomly, four fibers give an expected unordered five-summand relation count of about `0.01494` per uniform target; ten fibers give about `1.45915`. These are **conditional heuristics**, not measured relation yields or proved probability bounds.

## Compact quadratic membership circuit

The 46-bit prime divisor prevents decomposition of `D_m` entirely into univariate polynomial or rational composition factors of small degree. Composition degrees multiply, so some factor must include that prime divisor.

There is nevertheless a two-state straight-line circuit of logarithmic length. Maintain

\[
A=D_j(x),\qquad B=D_{j+1}(x).
\]

A binary zero bit updates to

\[
(A^2-2,\ AB-x),
\]

and a one bit updates to

\[
(AB-x,\ B^2-2).
\]

Starting from `(2,x)`, the 50-bit index `m` uses at most **100 quadratic state equations**. A product tree for ten distinct fiber constants adds **nine quadratic constraints**, and `v=x^2`, `y^2=x*v+7` adds **two** curve constraints. All variables must be solved in the base field; algebraic-closure solutions with extension-field y-coordinates do not belong to the desired factor base.

This is a low-degree circuit with auxiliary variables, **not** a low-degree univariate compositional chain. Its existence says nothing by itself about Groebner solving degree, sparse elimination cost, relation-finding time, or ECDLP complexity.

## Reproduction

```
python torus_parameter_check.py --fibers 10 --samples-per-fiber 64
```

FLINT 0.9.0 is loaded from the project vendor directory when present. The complete numerical check took approximately 0.67 seconds in the recorded environment. No private scalar was extracted and no five-point decomposition was solved in this parameter-construction task.
