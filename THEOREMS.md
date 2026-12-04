# Theorems to formalize

These are mathematical statements and proofs, not a report of completed Lean verification. No novelty claim is made. Definitions of the core targets are proposed in `project/TraceCriterion/Targets.lean`; those definitions have not been compiled.

## T1. Counting signs in a prime field

Let p be an odd prime, let r be a natural number with r < p, and let epsilon_i, indexed by Fin r, belong to {1, -1} in F_p. Then

\[
\sum_i\epsilon_i=(r:\mathbb F_p)
\quad\Longleftrightarrow\quad
\forall i,\ \epsilon_i=1.
\]

**Proof.** Let m count the indices where epsilon_i = -1. Because the characteristic is odd, 1 and -1 are distinct. Counting the two classes gives

\[
\sum_i\epsilon_i=(r:\mathbb F_p)-2(m:\mathbb F_p).
\]

If the sum is r, cancellation of nonzero 2 gives (m : F_p) = 0. Thus p divides m. But 0 <= m <= r < p, so m = 0. The converse follows by summing ones.

Keep the count m in the natural numbers. The expression r - 2m above is field subtraction after casting; natural-number subtraction would truncate and is not interchangeable with it.

## T2. Euler-character tuple criterion

Let p be an odd prime, r < p, and u : Fin r -> F_p, with u_i nonzero for every i. Then

\[
\sum_i u_i^{(p-1)/2}=(r:\mathbb F_p)
\quad\Longleftrightarrow\quad
\forall i,\ \exists y\in\mathbb F_p,\ y^2=u_i.
\]

**Proof.** Euler's criterion makes each power either 1 or -1, with value 1 exactly for squares. Apply T1.

mathlib's `ZMod.euler_criterion` uses exponent p / 2. For odd p this is (p - 1) / 2. Prove this natural-number equality if presenting the final theorem with the latter exponent. Distinctness of the u_i is not required.

### Why the guards matter

- Dropping r < p fails for p = r = 5 and all five u_i = 2. Every value is a nonsquare, but the sum of the five Euler powers is -5 = 5 = 0 in F_5.
- Dropping nonvanishing fails even with r < p: take p = 7, r = 5 and u = (3,3,3,0,1). The Euler powers are (-1,-1,-1,0,1), whose sum is -2 = 5 in F_7, despite three nonsquares.

These are counterexamples to weakened tuple statements. They do not assert that every additional constraint of the particular elliptic-curve application realizes the examples.

## T3. Trace in a finite product algebra

Let F be a field and B = F^r with coordinatewise algebra operations. For w in B,

\[
\operatorname{Tr}_{B/F}(w)=\sum_i w_i.
\]

Here trace means the trace of the F-linear map b -> wb. Its matrix in the coordinate basis is diagonal with entries w_i. This must be proved for the existing algebra-trace definition, rather than imposed as a replacement definition.

## T4. Trace in a split polynomial quotient

Let F be a field, r > 0, and x : Fin r -> F be injective. Define

\[
C(X)=\prod_i(X-x_i),\qquad A=F[X]/(C).
\]

For every polynomial f in F[X],

\[
\operatorname{Tr}_{A/F}([f])=\sum_i f(x_i).
\]

**Proof.** Evaluation induces an F-algebra equivalence

\[
\Phi:A\simeq_FF^r,\qquad\Phi([f])_i=f(x_i).
\]

Distinct roots give pairwise coprime linear factors, so the Chinese remainder theorem proves the equivalence. Alternatively use Lagrange interpolation and the kernel of evaluation. Algebra trace is invariant under the equivalence. Apply T3.

The construction and the formula for Phi([f]) are both proof obligations. A ring equivalence without scalar compatibility is not yet the required algebra equivalence. The quotient is generally a product of fields, not a field. In Lean, `AdjoinRoot C` models this quotient without an irreducibility assumption.

## T5. The general quotient-algebra character criterion

Let p be an odd prime, 0 < r < p, x : Fin r -> F_p injective, and

\[
C(X)=\prod_i(X-x_i),\qquad A=\mathbb F_p[X]/(C).
\]

Let g in F_p[X] satisfy g(x_i) != 0 for every i. Then

\[
\boxed{
\operatorname{Tr}_{A/\mathbb F_p}\left([g]^{(p-1)/2}\right)
=(r:\mathbb F_p)
\quad\Longleftrightarrow\quad
\forall i,\ \exists y\in\mathbb F_p,\ y^2=g(x_i).
}
\]

**Proof.** Quotient and evaluation maps preserve powers. Apply T4 to g^((p-1)/2) and then T2 to the tuple g(x_i).

This is the principal formalization target. It concerns a genuine algebra trace and is quantified over arbitrary odd primes, degrees, root tuples, and polynomials satisfying the guards.

### Stronger formulations and the original quintic application

For a monic, split, squarefree polynomial C with degree r, prove that its roots admit the required injective enumeration. Then derive a root-free formulation. This is a separate bridge, not merely a change of notation.

For the original application, take r = 5, p > 5, and g = X^3 + 7. If C is a monic quintic divisor of a split squarefree H and g is nonzero at all roots of H, prove that the hypotheses transfer to C. The conclusion says exactly that all five selected abscissae lift to F_p-points of y^2 = x^3 + 7. It does not choose signs, prove a prescribed group sum, or recover a discrete logarithm.

## U1. Six-point normalized conic uniqueness

Let K be any field. Let (x_i,y_i), i in Fin 6, satisfy y_i^2 = x_i^3 + 7, with pairwise distinct x_i. Write

\[
a=X^3+a_2X^2+a_1X+a_0,\qquad b=b_1X+b_0,
\]

and similarly a', b'. If

\[
a(x_i)+b(x_i)y_i=0,
\qquad
a'(x_i)+b'(x_i)y_i=0
\]

for every i, then a = a' and b = b'. This is uniqueness conditional on existence of such pairs; it does not assert existence for arbitrary six points.

**Proof.** Put u = a - a' and v = b - b'. Their degrees are at most 2 and 1. The polynomial

\[
N=u^2-(X^3+7)v^2
\]

has degree at most 5 and vanishes at all six distinct x_i. Therefore N = 0. Write u = u_2 X^2 + u_1 X + u_0 and v = v_s X + v_t. Compare the coefficients of degrees 5, 4, 3, 2, and 0 in that order. They force

\[
v_s=0,\quad u_2=0,\quad v_t=0,\quad u_1=0,\quad u_0=0.
\]

Each step uses a square equal to zero in a field. There is no division by 2 or 7, so this uniqueness statement itself does not require excluding characteristic 2 or 7. A general degree-parity proof, valid for any cubic g, is given in `BLUEPRINT.md`.

The proposed Lean target encodes the five coefficients as c : Fin 5 -> K, with c_0,c_1,c_2,c_3,c_4 corresponding to a_2,a_1,a_0,b_1,b_0, and concludes equality of the coefficient vectors.

## Extensions: do these only after their prerequisites

1. **Quintic Newton trace formulas.** Prove the companion-matrix identities and then prove that the matrix represents multiplication in the actual quotient. The identities alone do not prove the quotient statement.
2. **Frobenius descent.** First prove rationality of the six incidence points, all necessary nonvanishing and distinctness guards, and U1. Frobenius preserves the incidences and monic normalization, so U1 forces fixed coefficients. Prove that fixed coefficients belong to the prime field. A theorem assuming uniqueness is only an intermediate result until U1 is composed with it.
3. **Curve divisor/group-sum interpretation.** This is additional mathematics beyond T1-T5 and U1. It must not be silently included in a completion claim.

## Foundational references

- [Official mathlib Euler criterion APIs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LegendreSymbol/Basic.html)
- [Official mathlib algebra trace definition](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Trace/Defs.html)
- [Official mathlib trace invariance APIs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Trace/Basic.html)
- [Official mathlib polynomial quotient APIs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/AdjoinRoot.html)
- [Official mathlib polynomial root-count APIs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Roots.html)

The proofs above are our mathematical derivations from classical ingredients. These sources identify the ingredients and formal interfaces; they are not claims of priority for the exact combined statement.
