# Agreement for a sum of two coefficients related by rotation

Let n be the secp256k1 group order, N=(n−1)/2, and X the abscissae of nonidentity points. Each t in X identifies a scalar up to sign. Let ω be a primitive cube root in the coordinate field and H the subgroup of nonzero 64th powers in the scalar field. Consider a five-point selector that offers a single displacement direction per input. Require its candidate scalar, up to sign, to have the form

    F(t) = h(t) + h(ωt),     h : X → H ∪ {0}.

Both evaluations use the same function; for example h(t)=A(t)^64 for arbitrary A. The five-point signing and verification may reject the candidate. A randomized rule must have this form on each fixed random tape. The claim concerns a uniformly chosen target and a single run.

**Proposition.** The probability of a verified hit is at most 65/96, even with unlimited preprocessing.

**Proof.** The automorphism (x,y) ↦ (ωx,y) acts on the cyclic group by a scalar λ. It has order three on the group: secp256k1 has abscissae other than zero, and this map moves every such abscissa. Thus λ²+λ+1=0 modulo n. The induced action on signs has orbits of size three because λ is neither 1 nor −1. Its scalar labels on an orbit are represented by k, λk, λ²k.

Write a,b,c for the three h-values around an orbit. Its candidates are a+b, b+c, c+a. If all three are correct up to sign, some signing of these candidates sums to zero, by the identity for λ. Up to changing every sign there are two cases. If all signs agree, then a+b+c=0, so a+b=−c. If one sign differs, two edges sum to the third. For example (a+b)+(b+c)=c+a gives b=0, hence a+b=a. The other cases are cyclic permutations. In either case some correct candidate equals a vertex value up to sign. This value is nonzero because its target label is nonzero. Therefore that label belongs to H up to sign.

The standard order n satisfies n−1 ≡ 64 (mod 128). Hence H has odd order (n−1)/64 and does not contain −1. It contains λ since the index 64 is coprime to 3. Thus exactly 1/32 of the sign classes belong to ±H, and they form whole rotation orbits. On every other orbit at most two of the three targets can be correct. The total hit fraction is bounded by (1/32)+(31/32)(2/3)=65/96. Verification only reduces the count. The bound holds on every fixed random tape, so also after averaging. ∎

The result assumes that the two summands share the rotation rule across targets. It gives no bound of this size for unrelated functions A(t) and B(t), or for lists of several candidate directions. It bounds single-run agreement and makes no running-time claim for retries. The local signed-edge identity is formalized in TraceCriterion/RotationPairAgreement.lean.

## Sharpness for candidate agreement with unrestricted advice

The maximum agreement of the candidate function F itself is exactly 65/96. This lower construction concerns candidate agreement before any additional support-verification requirement. It uses label-dependent values, with no bound on the cost of constructing them.

For distinct nonzero r,s in the scalar field, there exist a,b,c in H with a+b=r and b+c=s. To see this, count b outside {0,r,s} for which b, r−b, s−b all belong to H. Expand the three subgroup indicators using the 64 powers of a multiplicative character of order 64. The constant term contributes (n−3)/64³. For each of the other terms the product of linear factors has at least one exponent between 1 and 63 at one of three distinct roots, so it is not a constant times a 64th power. The multiplicative-character Weil bound gives absolute value at most 2√n for the complete sum. Deleting the three excluded points changes it by at most 3. Averaging the terms gives a lower bound (n−3)/64³−2√n−3, positive at the standard scalar order. This implies the claim by taking a=r−b and c=s−b. See [Weil bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf).

On an ordinary orbit choose r=k and s=λk. They are distinct and nonzero. The preceding argument makes two adjacent candidates correct simultaneously. On an exceptional orbit choose representatives q₀,q₁,q₂ of the labels with sum zero and all three negatives in H (possible because λ belongs to H). Taking (a,b,c)=(−q₁,−q₂,−q₀) makes the three adjacent sums q₀,q₁,q₂. Rotation orbits are disjoint, hence their assignments combine into one function h on X. Every assigned value has a 64th root. The upper bound already proved therefore gives equality for the unrestricted candidate function. This argument makes no claim that the assigned values are cheaply computable from their abscissae.

## One scalar-field polynomial across all rotation orbits

Write [t] for the integer representative in [0,p−1] of a coordinate-field element. Suppose the entire candidate is F(t)=h(t)+h(ωt), where h(t)=P([t] mod n) for one fixed polynomial P over the scalar field. The allowed conversion and order of operations matter here. A polynomial 64th power is included; the proof does not require the image condition. For secp256k1, let L=floor(√p). If P has degree 1 ≤ d < n, the number of rotation orbits with at least two correct labels up to sign is at most

    4d [2(4L+1) + 1 + √(3p)].

For constant P no orbit has two correct labels, since the sign classes on an orbit are distinct.

**Rotation constraint.** On an orbit with two matches, start at a matching target whose successor also matches. Let x,y,z be the representatives of that target, its successor, and its second successor. They are nonzero and x+y+z=C for C=p or 2p, since 1+ω+ω²=0. The correct candidates have ratio α=λ or −λ modulo n. Therefore (x,y) is a zero modulo n of

    R(X,Y)=P(C−X−Y)+(1−α)P(Y)−αP(X).

This polynomial is nonzero for both signs and both choices of C. For d≥2 its mixed coefficient at X^(d−1)Y is (−1)^d d times the leading coefficient of P, nonzero as d<n. For d=1 the coefficient of X is −(1+α) times the leading coefficient, nonzero since λ has order three.

**Count on parallel lines.** Two of the (L+1)²>p integer pairs in [0,L]² have equal values of y−ωx modulo p. Their difference gives a nonzero (u,v) with |u|,|v|≤L and v≡ωu modulo p. Both components are nonzero. Every coordinate pair under consideration lies on one of the integer lines vx−uy=mp with |m|≤2L. The at most 4L+1 lines stay distinct modulo n: p and u are units there and 4L<n at the standard parameters. On each line substitute Y=(vX−mp)/u modulo n into R. Unless the line divides R, there are at most d possible residues X; each has at most two representatives in [0,p−1] since p<2n. For each integer x there is only one possible y=[ωx]. At most d of the distinct lines divide R, by the total degree.

On an exceptional line, differences (i,j) of distinct eligible lattice points satisfy i²+ij+j²≡0 modulo p. This positive integer is at least p, hence max(|i|,|j|)≥√(p/3). Along the line, order the points by their coordinate along the axis of greater variation. Consecutive points are separated by at least √(p/3) along that axis. Its available interval has length less than p, giving at most 1+√(3p) eligible points per exceptional line. Adding both contributions and the four choices of (C,α) proves the bound. Counting starts can overcount orbits, which preserves the upper bound.

There are (n−1)/6 orbits. With a dense table of polynomial coefficients charged to preprocessing, a budget of W word operations permits d≤W. For h=A^64 with A supplied densely the corresponding bound is d≤64W. No choices of the constants improve the orbit estimate at a fixed degree. Thus such formulas of cost o(√p) can match two labels on only a vanishing fraction of orbits in a family satisfying the same numeric hypotheses and n asymptotic to p. This conclusion about work uses the dense representation: arbitrary short circuits may have high degree. At most one label per remaining orbit can be correct, so this theorem alone gives no vanishing bound on the overall fraction of single-target successes.

## Single matches for fixed degree

Use the same mixed-field polynomial model. A success at abscissa x means that the point with predicted scalar F(x) has abscissa x; either scalar sign is accepted. Let B be an integer block size, r=d+2 ≤ B, and B<p. Put

    D = 2^(2r) r B^[d(d+1)].

For secp256k1, or for the same prime-order family with p>7, n asymptotic to p and the coordinate cubic irreducible, the number of successful abscissae is at most

    (d+1)(floor(p/B)+2 floor(√p)) + B binom(B,r) D.

This is a count of individual successes, independent of how many other labels on the same rotation orbit are correct.

**Blocks with no coordinate wrap.** Use the nonzero lattice vector (u,v) from the previous section. The p pairs (x,[ωx]) in the coordinate square split into chains of successive steps (u,v) that stay inside the square. A chain starts where its predecessor would be outside. There are at most |u|+|v| such points: the two coordinate projections are permutations, and exiting the square requires a coordinate in a boundary strip of the corresponding width. The nonzero x-step precludes cycles. Divide chains into blocks of length B and a possible shorter final block. There are at most floor(p/B)+2 floor(√p) blocks. Within each block the predicted scalar at position j is P(x+ju)+P(y+jv), a polynomial of degree at most d in j over the scalar field. Non-target abscissae count as failures.

**A block with r successes forces an elliptic relation.** Fix distinct offsets j₁,...,jᵣ in [0,B−1]. The signed maximal minors cᵢ of the matrix with columns (1,jᵢ,...,jᵢ^d) are nonzero integers; the Vandermonde product gives |cᵢ|≤B^[d(d+1)/2]. The column dependence annihilates the predicted scalars modulo n. If all r predictions are correct up to sign, their points Uᵢ=[Fᵢ]G satisfy Σ[cᵢ]Uᵢ=O and x(Uᵢ)=x+jᵢu.

**Uniform bound on exceptional starts.** Over an algebraic closure of the coordinate field take the smooth projective curve Y with function field obtained from the rational function field in X by adjoining the ordinates of Uᵢ above X+jᵢu. The cubics (X+jᵢu)³+7 are squarefree with pairwise disjoint roots. Indeed X³+7 is irreducible on secp256k1 (a root would give rational two-torsion); two conjugate roots cannot differ by a nonzero element of the prime field: iterating the corresponding Frobenius power three times would give three times that difference equal to zero. The offsets are distinct modulo p. A valuation at a root unique to each cubic proves square-class independence. Hence Y is connected, covers the X-line with degree 2^r, and permits independent sign changes. Each coordinate map Uᵢ:Y→E has degree 2^(r−1).

The sum map S=Σ[cᵢ]Uᵢ is nonconstant: flipping just U₁ changes it by [2c₁]U₁ up to sign, a nonconstant map. Its degree is at most D. In detail the degree of [cᵢ]Uᵢ is cᵢ² 2^(r−1). For maps f,g:Y→E the theorem of the square for the symmetric divisor (O) gives deg(f+g)+deg(f−g)=2deg(f)+2deg(g), with constants assigned degree zero. Iteration bounds the sum's degree by 2^(r−1) times the sum of the individual degrees, which is at most D. Each successful block start gives a point in S⁻¹(O); distinct starts have distinct X. There are at most D such starts for each offset pattern. There are binom(B,r) patterns. Charging at most B successes to each exceptional block and at most d+1 to every other block proves the estimate.

For fixed d and fixed B, division by N=(n−1)/2 and passage to the large-prime limit give limsup success ≤ 2(d+1)/B. Taking B arbitrarily large proves o(1) success, uniformly in P. The fraction of orbits with at least one match is at most three times the success fraction. On the actual secp256k1 parameters, d=5 and B=84 give a success fraction below 0.147. This numerical specialization concerns the larger class of degree-at-most-five polynomial candidates; the resulting estimate at d=64 is vacuous. Constants for the asymptotic statement depend on d. No bound in terms of unrestricted circuit size follows.

## Exceptional affine 64th powers at the standard parameters

Consider h(t)=(a x+b)^64 in the scalar field, where x is the canonical integer coordinate reduced modulo n. For a≠0, normalize by z=b/a and m=a^64 in H. Write y for the similarly converted coordinate of ωt. The candidate is m G_t(z), where G_t(Z)=(Z+x)^64+(Z+y)^64. There are n(n−1)/64 normalized parameter pairs. Let r(z,m) count correct target sign classes, and N=(n−1)/2.

For distinct targets t,u choose their canonical scalar labels k_t,k_u. If both candidates are correct up to sign then
G_u(z)=β G_t(z), where β is one of ±k_u/k_t. Neither ratio equals 1 since these are distinct sign classes. Each polynomial G_u−βG_t therefore has leading coefficient 2(1−β) and degree exactly 64. There are at most 128 possible z. For each such z a hit at t requires G_t(z)≠0 and m=±k_t/G_t(z). At most one choice lies in H, since −1 is outside H. This argument also applies if two coordinate representatives become equal after conversion modulo n.

Double counting unordered pairs of correct targets gives
Σ_(z,m) binom(r(z,m),2) ≤ 128 binom(N,2).
Thus the number of normalized parameter pairs attaining at least R≥2 matches is at most floor(128 N(N−1)/(R(R−1))). At R=N/3 this floor is 1152 for the standard order. For a=0 the candidate is constant and matches at most one sign class. This statement bounds how many formulas can be exceptional; it supplies no bound below one third for an adversarially chosen exceptional formula. It concerns a fixed formula used on every input, and is a paper proof.

## Third-target test at the actual secp256k1 parameters

For three independent uniform nonzero sign labels k,l,m, let f,g,h denote the squares of their polynomials G_t defined above. A simultaneous match by any normalized formula requires the two polynomials k²g−l²f and k²h−m²f to have a common root in the scalar field. A constant gcd excludes a simultaneous match, irrespective of how much preprocessing was used to choose the formula. Nonconstant or zero gcds are counted as inconclusive. The constant formulas (a=0) separately hit at most one label. 

The sample was fixed at 4096 triples, drawn with replacement using the operating-system random source and stored before testing. All 4096 gcds were constant. Let δ be the maximum population agreement of a single normalized formula. For a fixed maximizer, each trial lands entirely in its agreement set with probability δ³. The probability of observing only constant gcds is therefore at most (1−δ³)^4096. This is already a test of the maximum over the family; the maximizer depends only on the population, not on the sample. Inverting the test after zero inconclusive trials gives the one-sided 99.9% confidence upper bound (1−0.001^(1/4096))^(1/3) < 0.119. Under δ≥1/3 the probability of this outcome is below 2^(−223). The coprimality statements on the stored sample are exact. The population inference is statistical under the independent-uniform sampling model.

Replay from the repository root with `PYTHONPATH=.pylibs python3 rotation_triple_check.py`. The compressed sample has SHA-256 `8cf529336ab6ae837f7fe995ddf51222eb95d09ea98bae16fc9102104f2a1eaf`. Each label takes 32 bytes, big-endian, in draw order. The sample concerns the single fixed formula family in this section and the cube root chosen by the replay script.

## Deterministic criterion for strict one-third exclusion

All 12,288 labels in the stored third-target sample are distinct. As combinatorial statements alone, its 4096 incompatible triples imply at least 4096 misses. That implication is tight for these statements alone: deleting one label per triple leaves a set of size N−4096 containing none of the tested triples. This set is not asserted to be realizable by a formula.

A different set of triples gives a deterministic reduction. Use the sign-class group of nonzero labels modulo ±1. For each anchor k take the seven labels represented by ik for 1≤i≤7. They are distinct, and for each i the map k ↦ ik is bijective on sign classes. Let b(k) count the inconclusive gcd tests among the 35 triples in this block (a zero gcd is also inconclusive). For indices i,j,l, let f_i be the square of G for the abscissa of [ik]G. The two test polynomials are i² f_j−j² f_i and i² f_l−l² f_i: the common factor k² in the label weights cancels. Thus each of the 35 tests is a function of one anchor and three fixed multipliers. Candidate sign conventions do not affect the test.

Fix one formula. If it hits s labels in this block, then b(k)≥binom(s,3), and hence s≤2+b(k). If it hits M targets overall, double counting gives 7M≤2N+Σ_k b(k). Therefore the population inequality 3 Σ_k b(k)<N suffices to exclude one-third agreement for every fixed formula. This uses all anchors, with no sampling assumption. A per-triplet bound is also sufficient if the 35 bounds sum to less than N/3. No such population estimate is proved here. The coordinate operations that form [ik]G use the coordinate field, while the gcd uses the scalar field after conversion of canonical representatives. A univariate scalar-field root bound in the shift variable cannot automatically be applied to the anchor variable.

As a deterministic spot check, the existing squared_shape and inconclusive routines give b(k)=0 for k=1,...,16 (560 tests, counting triples once per anchor). The Lean declaration seven_anchor_bound checks the aggregate inference given the local inequality, the double count, and the population budget. It does not certify the missing budget.

## Partition into eight sign classes: seven triple patterns

Let L be the multiplicative group of nonzero labels modulo simultaneous identification of k with −k (thus |L|=N). Since 16 divides n−1, choose a scalar r of order 16. Its image in L has order eight. The cosets of the generated subgroup partition L into blocks of eight. Success in a block is tested for the same fixed formula throughout.

The 56 unordered triples in an eight-cycle fall into seven types under cyclic shift. No nonidentity shift stabilizes a triple: its orbits have even length. Lexicographically minimal index representatives, with indices modulo eight, are 012, 013, 014, 015, 016, 024, 025. For each type T let I_T count anchors k in L where the triple with labels k r^i (i in T) has an inconclusive gcd. Varying k counts every unordered triple of that type exactly once across all blocks.

Write E for the sum of these seven counts. In a block with s hits all binom(s,3) hit triples are inconclusive, so s ≤ 2 + the block's inconclusive count. Addition over the N/8 disjoint blocks gives M ≤ N/4 + E. Consequently E < N/12 suffices for strict one-third exclusion; it suffices separately to bound each I_T < N/84. This is equivalent to an inconclusive fraction below 1/84 averaged across the seven patterns, compared with 1/105 across the 35 in the preceding criterion. The two criteria concern different patterns. The order-16 scalar action need not be a low-degree coordinate rotation, so fewer patterns does not establish that their arithmetic bounds are easier.

For a reproducible spot check, choose the least positive quadratic nonresidue a≥2 modulo n and set r=a^((n−1)/16). For coset representatives k=1,...,16, take the smaller signed representative of each of k r^i, i=0,...,7, apply squared_shape to the eight labels, and run inconclusive on all 56 unordered triples. These cosets were disjoint and every gcd was constant (896 triples). Hence on this fixed set of 128 labels every single formula hits at most 32. The check is local; it does not prove a global bound on E. The Lean lemma eight_block_bound checks the aggregate inequality under the local and population hypotheses.

## A global character-sum target

Let J=±H in the scalar field. It has index 32 and contains −1, so membership is independent of the chosen representative of a scalar sign class. For nonconstant affine input a, normalize the candidate as m G_t(z) with m in H as above. Write k_t for the canonical label and set c(z)=#{t : G_t(z)/k_t belongs to J}. Every signed hit contributes to c(z), simultaneously for every scale m. A bound on max_z c(z) below N/3 would settle the deterministic one-third question.

Fix a scalar-field character χ of order 32 with kernel J and extend every character, including the trivial one, by zero at zero. Put S_j(z)=Σ_t χ^j(G_t(z)/k_t). Orthogonality gives 32 c(z)=Σ_{j=0}^{31} S_j(z), with S_0(z)≤N. Consequently a sufficient population estimate is Re Σ_{j=1}^{31} S_j(z)<29N/3 uniformly in z. Bounding each magnitude strictly below 29N/93 suffices but is stronger than needed.

There is an unconditional estimate in the opposite summation order. For fixed t with distinct converted coordinates x,y modulo n, the polynomial (Z+x)^64+(Z+y)^64 has 64 simple roots over the algebraic closure: the invertible Möbius map (Z+x)/(Z+y) identifies its roots with the 64 distinct roots of w^64=−1, none equal to 1. Thus the Weil bound for each nontrivial character sum over z is at most 63√n. There are at most three exceptional coordinates, since the two integer representatives differ by 0 or ±n when their reductions coincide, and multiplication by ω−1 is invertible modulo p. Averaging over z gives mean c(z)/N ≤ 1/32 + 63/√n + 3/N. This uses full-population summation, not sampled triples. It controls the average shift, not the worst shift. The unresolved estimate is uniform cancellation when summing over the actual target labels with z fixed.
