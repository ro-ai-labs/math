# Reading the BSD rank result of 19 December 2026

Checked on 20 December. [The linked alphaXiv page](https://www.alphaxiv.org/pdf/2612.birch-and-swinnerton-dyer-rank-conjecture) identifies the [896-page manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) at commit `25d68c071`, the revision in the separate local checkout `openai_math/`. The [formal theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean#L86-L106) identifies the order at one of the meromorphic continuation of Mathlib’s L-series with the rank of the rational point group, for every elliptic curve over the rationals. [Andrew Sutherland’s report](https://math.mit.edu/~drew/openai-bsd/index.html), updated at 05:50 UTC, records all 40 checks passing across five challenges on that commit. These are external checks. I read the theorem, scope and selected manuscript arguments without rerunning the formal builds.

The [scope document](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) reports a separate proof of finiteness of the Tate–Shafarevich group for abelian varieties over number fields. The general formula for the first nonzero Taylor coefficient over the rationals remains open. [Paper 07’s two twists](../preprints/explicit-class-field-theory/07-modular-curve-reciprocity-tower/companions/two_rank_twists.pdf) have explicit generators, 2-primary descent and interval estimates for the refined quotient that do not use the December result.

## From many primes to one point

[Pages 884–885](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf#page=884) use a fixed nonzero space of conditions to single out an algebraic point independently of the varying primes. For either coordinate of degree $d$, the local estimates force at least $0.98d$ degree-one primes above each sufficiently large rational prime. If $d>1$, even two above each such prime give more than linearly many ideals of bounded norm, a contradiction. The elementary counting argument only needs a fraction strictly greater than half. Establishing uniform local estimates for a single point is the difficult part.

## A conditional test for the ray action

Here is a direct consequence of Chebotarev suggested by the order of quantifiers in that argument. This is a separate observation and requires no BSD result. Fix one finite modulus, one auxiliary, and a tuple $x=(x_r)$ of algebraic values indexed by its ray group. The [higher trace manuscript](../preprints/explicit-class-field-theory/14-complex-cubic-class-fields-coleman/companions/higher_gamma_traces.pdf#page=11) supplies a proposed algebraicity proof. Let $H/K$ be the predicted ray extension, $L/K$ a finite Galois extension containing $H$ and the tuple, and $N=\operatorname{Gal}(L/H)$.

Fix a ray class $s$. For each unramified prime $v$ of $K$ with Artin class $s$, take the fraction of primes $w$ of $L$ above $v$ where
$$
 x_r^{\mathrm{N}v} \equiv x_{sr} \pmod{w}\quad\text{for every }r.
$$
Ignore finitely many denominators. If the limiting mean of these fractions over such $v$ is greater than $1/2$, every lift of $s$ sends $x_r$ to $x_{sr}$ for every $r$. In particular the tuple lies in $H$. Repeating for generators gives the prescribed Artin action.

Indeed discard also primes dividing a nonzero difference $g(x_r)-x_{sr}$ for any $g$ in $\operatorname{Gal}(L/K)$. The congruence now holds exactly for Frobenius elements carrying the tuple to its proposed translate. Over one $v$ the primes sample that Frobenius conjugacy class uniformly. Chebotarev gives a uniform mean over the entire fiber above $s$, since $H/K$ is abelian. The successful elements of the fiber form either the empty set or a coset of the pointwise stabilizer of the tuple in $N$. The possible mean values are therefore zero and reciprocals of indices. A strict majority forces the full fiber. Its pairwise quotients exhaust $N$, proving the assertion.

The missing input is a proof of these congruences for the analytic tuple at a sufficient set of primes. Algebraicity, the complex distribution relations and finitely many successful reductions alone do not supply it. Even success would leave the unit property to prove.
