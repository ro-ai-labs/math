import Mathlib.Tactic
import Paper5

/-!
# Paper 06. Algebra of flag cocycles and unit pairings

The determinant identities apply over a Laurent field before taking constant
terms. The prism identity compares the two choices of vertices. Torus pairings
of invariant cocycles obey the determinant law and ignore invariant coboundaries.
For the cubic family, we check the plane and axis coefficients, the cyclic sum
and its Vandermonde difference. The discriminant identities concern polynomials.

The manuscript gives the distributional arguments, estimates, arithmetic
hypotheses and passage to special values. Separate exact computations evaluate
the elliptic functions at the required division points.
-/

namespace Paper6

/-- Exact 3x3 determinant of column vectors u, v, w over any commutative ring R. -/
def det3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1)
  - u 1 * (v 0 * w 2 - v 2 * w 0)
  + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Standard bilinear pairing m · v in R^3. -/
def dot3 {R : Type*} [CommRing R] (m v : Fin 3 → R) : R :=
  m 0 * v 0 + m 1 * v 1 + m 2 * v 2

/-- Action of a 3x3 matrix g (given by rows) on a column vector v. -/
def matVec3 {R : Type*} [CommRing R] (g : Fin 3 → Fin 3 → R) (v : Fin 3 → R) : Fin 3 → R :=
  fun i => g i 0 * v 0 + g i 1 * v 1 + g i 2 * v 2

/-- Transpose action g^T m on a covector m. -/
def matTransposeVec3 {R : Type*} [CommRing R] (g : Fin 3 → Fin 3 → R) (m : Fin 3 → R) : Fin 3 → R :=
  fun j => g 0 j * m 0 + g 1 j * m 1 + g 2 j * m 2

/-- Determinant of a 3x3 matrix g given by rows. -/
def matDet3 {R : Type*} [CommRing R] (g : Fin 3 → Fin 3 → R) : R :=
  g 0 0 * (g 1 1 * g 2 2 - g 1 2 * g 2 1)
  - g 0 1 * (g 1 0 * g 2 2 - g 1 2 * g 2 0)
  + g 0 2 * (g 1 0 * g 2 1 - g 1 1 * g 2 0)

/-- 1. Pointwise 4-term Plucker determinant identity in R^3 (Cramer linear dependence).
Instantiating R = K((eps)) yields exact pointwise 4-term cancellation of the infinitesimal-flag
kernel K_eps(M_0, M_1, M_2; m) at every m != 0, including all singular hyperplanes and lines. -/
theorem plucker_four_term_det3 {R : Type*} [CommRing R]
    (m v0 v1 v2 v3 : Fin 3 → R) :
    dot3 m v0 * det3 v1 v2 v3
    - dot3 m v1 * det3 v0 v2 v3
    + dot3 m v2 * det3 v0 v1 v3
    - dot3 m v3 * det3 v0 v1 v2 = 0 := by
  unfold dot3 det3
  ring

/-- Rational 3-vector cocycle kernel F(v0, v1, v2; m) over any field K. -/
def flagKernel {K : Type*} [Field K] (m v0 v1 v2 : Fin 3 → K) : K :=
  det3 v0 v1 v2 / (dot3 m v0 * dot3 m v1 * dot3 m v2)

/-- 2. Exact 4-term cocycle identity for the rational flag kernel over any field K
(in particular over the formal Laurent field K((eps)) for any m != 0). -/
theorem infinitesimal_flag_four_term_cocycle {K : Type*} [Field K]
    (m v0 v1 v2 v3 : Fin 3 → K)
    (h0 : dot3 m v0 ≠ 0) (h1 : dot3 m v1 ≠ 0)
    (h2 : dot3 m v2 ≠ 0) (h3 : dot3 m v3 ≠ 0) :
    flagKernel m v1 v2 v3 - flagKernel m v0 v2 v3
    + flagKernel m v0 v1 v3 - flagKernel m v0 v1 v2 = 0 := by
  unfold flagKernel
  have hpl := plucker_four_term_det3 m v0 v1 v2 v3
  field_simp [h0, h1, h2, h3]
  linear_combination hpl

/-- 3. Multiplicativity of det3 under 3x3 matrix action. -/
theorem det3_matVec3 {R : Type*} [CommRing R]
    (g : Fin 3 → Fin 3 → R) (v0 v1 v2 : Fin 3 → R) :
    det3 (matVec3 g v0) (matVec3 g v1) (matVec3 g v2) =
      matDet3 g * det3 v0 v1 v2 := by
  unfold det3 matVec3 matDet3
  ring

/-- Adjointness of dot3 under matrix transpose. -/
theorem dot3_matVec3 {R : Type*} [CommRing R]
    (g : Fin 3 → Fin 3 → R) (m v : Fin 3 → R) :
    dot3 m (matVec3 g v) = dot3 (matTransposeVec3 g m) v := by
  unfold dot3 matVec3 matTransposeVec3
  ring

/-- 4. Exact SL_3-equivariance of the infinitesimal-flag kernel F(g v0, g v1, g v2; m)
= F(v0, v1, v2; g^T m) whenever det(g) = 1. -/
theorem sl3_kernel_equivariance {K : Type*} [Field K]
    (g : Fin 3 → Fin 3 → K) (hg : matDet3 g = 1)
    (m v0 v1 v2 : Fin 3 → K) :
    flagKernel m (matVec3 g v0) (matVec3 g v1) (matVec3 g v2) =
      flagKernel (matTransposeVec3 g m) v0 v1 v2 := by
  unfold flagKernel
  rw [det3_matVec3, hg, one_mul, dot3_matVec3, dot3_matVec3, dot3_matVec3]

/-- 5. Complex 2D Projective Shintani Telescoping: exact 1D partial-fraction boundary
telescoping identity across the unique contributing transition Sigma_0 -> Sigma_1. -/
theorem projective_shintani_boundary_telescope {K : Type*} [Field K]
    (L0 L1 L2 u0 u1 v0 v1 : K)
    (hL0 : L0 ≠ 0) (hL1 : L1 ≠ 0) (hL2 : L2 ≠ 0)
    (hDu : L0 * u0 + L1 * u1 ≠ 0) (hDv : L0 * v0 + L1 * v1 ≠ 0) :
    (u0 * v1 - u1 * v0) / (L2 * (L0 * u0 + L1 * u1) * (L0 * v0 + L1 * v1)) =
      (1 / (L0 * L1 * L2)) *
        ((L1 * v1) / (L0 * v0 + L1 * v1) - (L1 * u1) / (L0 * u0 + L1 * u1)) := by
  rw [div_sub_div _ _ hDv hDu]
  have h1 : L2 * (L0 * u0 + L1 * u1) * (L0 * v0 + L1 * v1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hL2 hDu) hDv
  have h2 : L0 * L1 * L2 ≠ 0 := mul_ne_zero (mul_ne_zero hL0 hL1) hL2
  have h3 : (L0 * v0 + L1 * v1) * (L0 * u0 + L1 * u1) ≠ 0 := mul_ne_zero hDv hDu
  rw [div_mul_div_comm, div_eq_div_iff h1 (mul_ne_zero h2 h3)]
  ring

/-- 6. Discrete-lattice denominator perturbation factorization along the boundary
transition Sigma_0 -> Sigma_1, isolating the O(e^{-cR}) decay when |u0 u1 u2| = 1. -/
theorem shintani_discrete_denominator_error_algebra {K : Type*} [Field K]
    (D0u D0v L2 u2 v2 : K)
    (hDu : D0u + L2 * u2 ≠ 0) (hDv : D0v + L2 * v2 ≠ 0)
    (hD0u : D0u ≠ 0) (hD0v : D0v ≠ 0) :
    1 / ((D0u + L2 * u2) * (D0v + L2 * v2)) - 1 / (D0u * D0v) =
      -(L2 * (u2 * (D0v + L2 * v2) + v2 * D0u)) /
        ((D0u + L2 * u2) * (D0v + L2 * v2) * D0u * D0v) := by
  field_simp [hDu, hDv, hD0u, hD0v]
  ring

/-! ### Comparing choices of vertices -/

/-- Two triangles joining the edges with endpoints given by f and g. -/
def prismEdge {X Y M : Type*} [AddCommGroup M] (Ψ : X → X → X → M)
    (f g : Y → X) (x y : Y) : M :=
  Ψ (f x) (g x) (g y) - Ψ (f x) (f y) (g y)

/-- The change of a two-cocycle along two vertex maps is an edge coboundary. -/
theorem mixed_prism_identity {X Y M : Type*} [AddCommGroup M] (Ψ : X → X → X → M)
    (h : ∀ a b c d, Ψ b c d - Ψ a c d + Ψ a b d - Ψ a b c = 0)
    (f g : Y → X) (x y z : Y) :
    Ψ (g x) (g y) (g z) - Ψ (f x) (f y) (f z) =
      prismEdge Ψ f g y z - prismEdge Ψ f g x z + prismEdge Ψ f g x y := by
  have face (a b c d : X) : Ψ b c d = Ψ a c d - Ψ a b d + Ψ a b c := by
    rw [← sub_eq_zero]
    convert h a b c d using 1
    abel
  unfold prismEdge
  rw [face (f x) (g x) (g y) (g z), face (f x) (f y) (g y) (g z),
    face (f x) (f y) (f z) (g z)]
  abel

/-! ### Abstract Group-Cohomology H^2 Torus Pairing for Left-Invariant 2-Cocycles -/

section GroupCocycle

variable {G : Type*} [Group G] {M : Type*} [AddCommGroup M]

/-- Homogeneous left-invariant 2-cocycle on a group G with values in an abelian group M. -/
structure LeftInvariantTwoCocycle (G : Type*) [Group G] (M : Type*) [AddCommGroup M] where
  val : G → G → G → M
  left_inv : ∀ g x y z, val (g * x) (g * y) (g * z) = val x y z
  cocycle : ∀ x0 x1 x2 x3, val x1 x2 x3 - val x0 x2 x3 + val x0 x1 x3 - val x0 x1 x2 = 0

/-- Torus pairing P(A, B) = Psi(1, A, AB) - Psi(1, B, AB) attached to a 2-cocycle Psi. -/
def torusPairing (Ψ : LeftInvariantTwoCocycle G M) (A B : G) : M :=
  Ψ.val 1 A (A * B) - Ψ.val 1 B (A * B)

/-- An invariant change on edges contributes zero on a commuting square. -/
theorem torus_pairing_change_by_coboundary (Ψ Φ : LeftInvariantTwoCocycle G M)
    (edge : G → G → M) (hinv : ∀ u v w, edge (u * v) (u * w) = edge v w)
    (hd : ∀ u v w, Ψ.val u v w - Φ.val u v w = edge v w - edge u w + edge u v)
    {A B : G} (hAB : A * B = B * A) :
    torusPairing Ψ A B = torusPairing Φ A B := by
  have eA : edge A (A * B) = edge 1 B := by simpa using hinv A 1 B
  have eB : edge B (A * B) = edge 1 A := by rw [hAB]; simpa using hinv B 1 A
  unfold torusPairing
  rw [← sub_eq_zero, sub_sub_sub_comm, hd, hd, eA, eB]
  abel

/-- 7. Exact skew-symmetry P(B, A) = -P(A, B) on any commuting pair (A, B). -/
theorem torus_pairing_skew_symmetry (Ψ : LeftInvariantTwoCocycle G M)
    {A B : G} (hAB : A * B = B * A) :
    torusPairing Ψ B A = -torusPairing Ψ A B := by
  unfold torusPairing
  rw [← hAB]
  abel

/-- Vanishing on the identity in the first argument: P(1, B) = 0. -/
theorem torus_pairing_one_left (Ψ : LeftInvariantTwoCocycle G M) (B : G) :
    torusPairing Ψ 1 B = 0 := by
  unfold torusPairing
  have h1 := Ψ.cocycle 1 1 1 B
  have h2 := Ψ.cocycle 1 1 B B
  simp only [one_mul]
  -- Psi(1,1,B) - Psi(1,B,B) = 0: use cocycle(1,1,1,B) => Psi(1,1,B) = Psi(1,1,1)
  -- and left_inv(B, 1, 1, 1): Psi(B,B,B) = Psi(1,1,1), cocycle(1,B,B,B) => Psi(1,B,B) = Psi(B,B,B)!
  have h3 := Ψ.cocycle 1 B B B
  have hB : Ψ.val B B B = Ψ.val 1 1 1 := by
    simpa using Ψ.left_inv B 1 1 1
  have hA : Ψ.val 1 1 B = Ψ.val 1 1 1 :=
    sub_eq_zero.mp (by rw [← h1]; abel)
  have hC : Ψ.val 1 B B = Ψ.val B B B :=
    (sub_eq_zero.mp (by rw [← h3]; abel)).symm
  rw [hA, hC, hB, sub_self]

/-- 8. Left bilinearity when both factors centralize B. -/
theorem torus_pairing_bilinear_left (Ψ : LeftInvariantTwoCocycle G M)
    {A1 A2 B : G} (h1B : A1 * B = B * A1) (h2B : A2 * B = B * A2) :
    torusPairing Ψ (A1 * A2) B = torusPairing Ψ A1 B + torusPairing Ψ A2 B := by
  unfold torusPairing
  -- Rewrite P(A2, B) by left-translating by A1:
  have hT1 : Ψ.val 1 A2 (A2 * B) = Ψ.val A1 (A1 * A2) (A1 * A2 * B) := by
    simpa [mul_assoc] using (Ψ.left_inv A1 1 A2 (A2 * B)).symm
  have hT2 : Ψ.val 1 B (A2 * B) = Ψ.val A1 (A1 * B) (A1 * A2 * B) := by
    simpa [mul_assoc] using (Ψ.left_inv A1 1 B (A2 * B)).symm
  -- Rewrite B * (1, A1, A1*A2) = (B, A1*B, A1*A2*B) using commutativity:
  have hB1 : Ψ.val B (A1 * B) (A1 * A2 * B) = Ψ.val 1 A1 (A1 * A2) := by
    have h := Ψ.left_inv B 1 A1 (A1 * A2)
    have e1 : B * 1 = B := mul_one B
    have e2 : B * A1 = A1 * B := h1B.symm
    have e3 : B * (A1 * A2) = A1 * A2 * B := by
      rw [← mul_assoc, ← h1B, mul_assoc, ← h2B, ← mul_assoc]
    rw [e1, e2, e3] at h
    exact h
  -- Three 4-term cocycle identities (triangulating the prism):
  have c1 := Ψ.cocycle 1 A1 (A1 * A2) (A1 * A2 * B)
  have c2 := Ψ.cocycle 1 A1 (A1 * B) (A1 * A2 * B)
  have c3 := Ψ.cocycle 1 B (A1 * B) (A1 * A2 * B)
  rw [hT1, hT2]
  -- Eliminate Ψ.val 1 A1 (A1 * A2) via hB1 and solve linearly in the abelian group M!
  rw [← hB1] at c1
  have hsum :
      (Ψ.val 1 (A1 * A2) (A1 * A2 * B) - Ψ.val 1 B (A1 * A2 * B))
      - ((Ψ.val 1 A1 (A1 * B) - Ψ.val 1 B (A1 * B))
        + (Ψ.val A1 (A1 * A2) (A1 * A2 * B) - Ψ.val A1 (A1 * B) (A1 * A2 * B)))
      = -(Ψ.val A1 (A1 * A2) (A1 * A2 * B) - Ψ.val 1 (A1 * A2) (A1 * A2 * B)
          + Ψ.val 1 A1 (A1 * A2 * B) - Ψ.val B (A1 * B) (A1 * A2 * B))
        + (Ψ.val A1 (A1 * B) (A1 * A2 * B) - Ψ.val 1 (A1 * B) (A1 * A2 * B)
          + Ψ.val 1 A1 (A1 * A2 * B) - Ψ.val 1 A1 (A1 * B))
        - (Ψ.val B (A1 * B) (A1 * A2 * B) - Ψ.val 1 (A1 * B) (A1 * A2 * B)
          + Ψ.val 1 B (A1 * A2 * B) - Ψ.val 1 B (A1 * B)) := by abel
  rw [c1, c2, c3] at hsum
  simp only [neg_zero, add_zero, sub_zero] at hsum
  exact sub_eq_zero.mp hsum

/-- 9. Exact right bilinearity P(A, B1 * B2) = P(A, B1) + P(A, B2) on commuting elements. -/
theorem torus_pairing_bilinear_right (Ψ : LeftInvariantTwoCocycle G M)
    {A B1 B2 : G} (hA1 : A * B1 = B1 * A) (hA2 : A * B2 = B2 * A) :
    torusPairing Ψ A (B1 * B2) = torusPairing Ψ A B1 + torusPairing Ψ A B2 := by
  have hA12 : A * (B1 * B2) = (B1 * B2) * A := by
    rw [← mul_assoc, hA1, mul_assoc, hA2, ← mul_assoc]
  rw [← neg_neg (torusPairing Ψ A (B1 * B2)), ← torus_pairing_skew_symmetry Ψ hA12]
  rw [torus_pairing_bilinear_left Ψ hA1.symm hA2.symm]
  rw [torus_pairing_skew_symmetry Ψ hA1, torus_pairing_skew_symmetry Ψ hA2]
  abel

/-- 10. Conjugation invariance for a commuting pair and arbitrary conjugating element. -/
theorem torus_pairing_conjugation_invariance (Ψ : LeftInvariantTwoCocycle G M)
    {A B : G} (hAB : A * B = B * A) (X : G) :
    torusPairing Ψ (X * A * X⁻¹) (X * B * X⁻¹) = torusPairing Ψ A B := by
  unfold torusPairing
  set Y : G := X⁻¹
  -- Simplify (X * A * X⁻¹) * (X * B * X⁻¹) = X * (A * B) * Y
  have hprod : (X * A * X⁻¹) * (X * B * X⁻¹) = X * (A * B) * Y := by
    simp [Y, mul_assoc]
  rw [hprod]
  -- Left-translate the LHS by Y = X⁻¹ so it becomes Psi(Y, A*Y, A*B*Y) - Psi(Y, B*Y, A*B*Y):
  have hL1 : Ψ.val 1 (X * A * Y) (X * (A * B) * Y) = Ψ.val Y (A * Y) (A * B * Y) := by
    simpa [Y, mul_assoc] using (Ψ.left_inv Y 1 (X * A * Y) (X * (A * B) * Y)).symm
  have hL2 : Ψ.val 1 (X * B * Y) (X * (A * B) * Y) = Ψ.val Y (B * Y) (A * B * Y) := by
    simpa [Y, mul_assoc] using (Ψ.left_inv Y 1 (X * B * Y) (X * (A * B) * Y)).symm
  rw [hL1, hL2]
  -- Left-invariance identifies opposite side triangles of the triangular prism (1, A, AB) x {1, Y}:
  have sA1 : Ψ.val A (A * B) (A * B * Y) = Ψ.val 1 B (B * Y) := by
    simpa [mul_assoc] using Ψ.left_inv A 1 B (B * Y)
  have sA2 : Ψ.val A (A * Y) (A * B * Y) = Ψ.val 1 Y (B * Y) := by
    simpa [mul_assoc] using Ψ.left_inv A 1 Y (B * Y)
  have sB1 : Ψ.val B (A * B) (A * B * Y) = Ψ.val 1 A (A * Y) := by
    have h := Ψ.left_inv B 1 A (A * Y)
    have e1 : B * 1 = B := mul_one B
    have e2 : B * A = A * B := hAB.symm
    have e3 : B * (A * Y) = A * B * Y := by rw [← mul_assoc, hAB.symm]
    rw [e1, e2, e3] at h
    exact h
  have sB2 : Ψ.val B (B * Y) (A * B * Y) = Ψ.val 1 Y (A * Y) := by
    have h := Ψ.left_inv B 1 Y (A * Y)
    have e1 : B * 1 = B := mul_one B
    have e2 : B * (A * Y) = A * B * Y := by rw [← mul_assoc, hAB.symm]
    rw [e1, e2] at h
    exact h
  -- Six tetrahedra decomposing the prism with base (1, A, AB) - (1, B, AB) and top (Y, AY, ABY) - (Y, BY, ABY):
  have t1 := Ψ.cocycle 1 A (A * B) (A * B * Y)
  have t2 := Ψ.cocycle 1 A (A * Y) (A * B * Y)
  have t3 := Ψ.cocycle 1 Y (A * Y) (A * B * Y)
  have t4 := Ψ.cocycle 1 B (A * B) (A * B * Y)
  have t5 := Ψ.cocycle 1 B (B * Y) (A * B * Y)
  have t6 := Ψ.cocycle 1 Y (B * Y) (A * B * Y)
  rw [sA1] at t1
  rw [sA2] at t2
  rw [sB1] at t4
  rw [sB2] at t5
  have hcomb :
      (Ψ.val Y (A * Y) (A * B * Y) - Ψ.val Y (B * Y) (A * B * Y))
      - (Ψ.val 1 A (A * B) - Ψ.val 1 B (A * B))
      = (Ψ.val 1 B (B * Y) - Ψ.val 1 (A * B) (A * B * Y) + Ψ.val 1 A (A * B * Y) - Ψ.val 1 A (A * B))
      - (Ψ.val 1 Y (B * Y) - Ψ.val 1 (A * Y) (A * B * Y) + Ψ.val 1 A (A * B * Y) - Ψ.val 1 A (A * Y))
      + (Ψ.val Y (A * Y) (A * B * Y) - Ψ.val 1 (A * Y) (A * B * Y) + Ψ.val 1 Y (A * B * Y) - Ψ.val 1 Y (A * Y))
      - (Ψ.val 1 A (A * Y) - Ψ.val 1 (A * B) (A * B * Y) + Ψ.val 1 B (A * B * Y) - Ψ.val 1 B (A * B))
      + (Ψ.val 1 Y (A * Y) - Ψ.val 1 (B * Y) (A * B * Y) + Ψ.val 1 B (A * B * Y) - Ψ.val 1 B (B * Y))
      - (Ψ.val Y (B * Y) (A * B * Y) - Ψ.val 1 (B * Y) (A * B * Y) + Ψ.val 1 Y (A * B * Y) - Ψ.val 1 Y (B * Y)) := by
    abel
  rw [t1, t2, t3, t4, t5, t6] at hcomb
  simp only [add_zero, sub_zero] at hcomb
  exact sub_eq_zero.mp hcomb

/-- Exact integer-power linearity P(g^a, h) = a • P(g, h) on commuting pairs. -/
theorem torus_pairing_zpow_left (Ψ : LeftInvariantTwoCocycle G M)
    {g h : G} (hgh : g * h = h * g) (a : ℤ) :
    torusPairing Ψ (g ^ a) h = a • torusPairing Ψ g h := by
  have hcomm_nat : ∀ n : ℕ, g ^ n * h = h * g ^ n := fun n => Commute.pow_left hgh n
  have hnat : ∀ n : ℕ, torusPairing Ψ (g ^ n) h = (n : ℤ) • torusPairing Ψ g h := by
    intro n
    induction n with
    | zero => simp [torus_pairing_one_left]
    | succ k ih =>
      rw [pow_succ, torus_pairing_bilinear_left Ψ (hcomm_nat k) hgh, ih]
      push_cast
      rw [add_zsmul, one_zsmul]
  cases a with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have hpow_eq : g ^ Int.negSucc n = (g ^ (n + 1))⁻¹ := zpow_negSucc g n
    have hinv : g ^ Int.negSucc n * g ^ (n + 1) = 1 := by
      rw [hpow_eq, inv_mul_cancel]
    have hcm1 : g ^ Int.negSucc n * h = h * g ^ Int.negSucc n := by
      rw [hpow_eq]
      exact (Commute.pow_left hgh (n + 1)).inv_left
    have hsum := torus_pairing_bilinear_left Ψ hcm1 (hcomm_nat (n + 1))
    rw [hinv, torus_pairing_one_left, hnat (n + 1)] at hsum
    have hneg : torusPairing Ψ (g ^ Int.negSucc n) h = -(((n + 1 : ℕ) : ℤ) • torusPairing Ψ g h) :=
      eq_neg_of_add_eq_zero_left hsum.symm
    rw [hneg, Int.negSucc_eq, neg_zsmul]
    push_cast
    rfl

/-- 11. Exact Z^2 bilinear determinant law P(g^a h^b, g^c h^d) = (ad - bc) • P(g, h)
for any commuting generators g, h in G and arbitrary integers a, b, c, d. -/
theorem torus_pairing_z2_determinant_law (Ψ : LeftInvariantTwoCocycle G M)
    {g h : G} (hgh : g * h = h * g) (a b c d : ℤ) :
    torusPairing Ψ (g ^ a * h ^ b) (g ^ c * h ^ d) =
      (a * d - b * c) • torusPairing Ψ g h := by
  have hself_g : torusPairing Ψ g g = 0 := by
    unfold torusPairing
    exact sub_self _
  have hself_h : torusPairing Ψ h h = 0 := by
    unfold torusPairing
    exact sub_self _
  have h_gg : ∀ x y : ℤ, torusPairing Ψ (g ^ x) (g ^ y) = 0 := by
    intro x y
    rw [torus_pairing_zpow_left Ψ (Commute.zpow_right rfl y) x]
    have h1g : torusPairing Ψ g (g ^ y) = -torusPairing Ψ (g ^ y) g :=
      torus_pairing_skew_symmetry Ψ (Commute.zpow_left rfl y)
    rw [h1g, torus_pairing_zpow_left Ψ rfl y, hself_g, smul_zero, neg_zero, smul_zero]
  have h_hh : ∀ x y : ℤ, torusPairing Ψ (h ^ x) (h ^ y) = 0 := by
    intro x y
    rw [torus_pairing_zpow_left Ψ (Commute.zpow_right rfl y) x]
    have h1h : torusPairing Ψ h (h ^ y) = -torusPairing Ψ (h ^ y) h :=
      torus_pairing_skew_symmetry Ψ (Commute.zpow_left rfl y)
    rw [h1h, torus_pairing_zpow_left Ψ rfl y, hself_h, smul_zero, neg_zero, smul_zero]
  have h_gh : ∀ x y : ℤ, torusPairing Ψ (g ^ x) (h ^ y) = (x * y) • torusPairing Ψ g h := by
    intro x y
    rw [torus_pairing_zpow_left Ψ (Commute.zpow_right hgh y) x]
    have hflip : torusPairing Ψ g (h ^ y) = -torusPairing Ψ (h ^ y) g :=
      torus_pairing_skew_symmetry Ψ (Commute.zpow_left hgh.symm y)
    rw [hflip, torus_pairing_zpow_left Ψ hgh.symm y, torus_pairing_skew_symmetry Ψ hgh]
    simp [mul_zsmul]
  have h_hg : ∀ x y : ℤ, torusPairing Ψ (h ^ x) (g ^ y) = -(x * y) • torusPairing Ψ g h := by
    intro x y
    have hcm : g ^ y * h ^ x = h ^ x * g ^ y := Commute.zpow_zpow hgh y x
    rw [torus_pairing_skew_symmetry Ψ hcm, h_gh y x, mul_comm y x, neg_zsmul]
  have hc1 : g ^ a * (g ^ c * h ^ d) = (g ^ c * h ^ d) * g ^ a :=
    Commute.mul_right (Commute.zpow_zpow rfl a c) (Commute.zpow_zpow hgh a d)
  have hc2 : h ^ b * (g ^ c * h ^ d) = (g ^ c * h ^ d) * h ^ b :=
    Commute.mul_right (Commute.zpow_zpow hgh.symm b c) (Commute.zpow_zpow rfl b d)
  rw [torus_pairing_bilinear_left Ψ hc1 hc2]
  rw [torus_pairing_bilinear_right Ψ (Commute.zpow_zpow rfl a c) (Commute.zpow_zpow hgh a d)]
  rw [torus_pairing_bilinear_right Ψ (Commute.zpow_zpow hgh.symm b c) (Commute.zpow_zpow rfl b d)]
  rw [h_gg a c, h_hh b d, h_gh a d, h_hg b c]
  simp only [zero_add, add_zero]
  rw [sub_eq_add_neg, add_zsmul, neg_zsmul]

end GroupCocycle

/-! ### Laurent coefficients for the cyclic matrix with diagonal a, b, c -/

/-- On the nonexceptional part of a coordinate plane the denominator starts
with Y² Z times the parameter. Extract the constant term of the simple pole. -/
theorem cyclic_plane_constant_term {K : Type*} [Field K]
    (a b c Y Z : K) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    (a + b + c) / (Y^2 * Z) -
        (((a+b)*Y + Z)*Y*Z + Y*(b*Y + Z)*Z + Y^2*(c*Z)) / (Y^2 * Z)^2 =
      -b / (Y^2 * Z) - 2 / Y^3 := by
  field_simp
  ring

/-- The axis contribution after restoring the omitted term of the plane sum. -/
def axisCubic {R : Type*} [CommRing R] (a b c : R) : R :=
  a^2*b + a*b^2 - (b+c)*(a^2 + a*b + b^2) + (b+c)^2*(a+b) - (b+c)^3

/-- On a coordinate axis the denominator has order three. Divide the numerator
by (1 + (b+c)X)(1 + cX + c²X²) through degree three. -/
theorem cyclic_axis_constant_term {R : Type*} [CommRing R] (a b c : R) :
    let d₁ := b + 2*c
    let d₂ := b*c + 2*c^2
    let d₃ := (b+c)*c^2
    let n₁ := a+b+c
    let n₂ := a^2 + b^2 + c^2 + a*b + b*c + c*a
    let n₃ := a^2*(b+c) + b^2*(c+a) + c^2*(a+b) + a*b*c - 2
    let q₁ := n₁ - d₁
    let q₂ := n₂ - d₁*q₁ - d₂
    n₃ - d₁*q₂ - d₂*q₁ - d₃ = axisCubic a b c - 2 := by
  unfold axisCubic
  dsimp only
  ring

/-- Sum of the three corrected axis coefficients. -/
def cyclicCubic {R : Type*} [CommRing R] (a b c : R) : R :=
  axisCubic a b c + axisCubic b c a + axisCubic c a b

/-- Swapping two diagonal entries extracts precisely the Vandermonde product. -/
theorem cyclic_cubic_vandermonde {R : Type*} [CommRing R] (a b c : R) :
    cyclicCubic a b c - cyclicCubic b a c = (a-b)*(a-c)*(b-c) := by
  unfold cyclicCubic axisCubic
  ring

/-- The two triangles with common Fourier argument have the same generic and
plane terms. Here s and t are the conjugated shifts in the cubic polynomial. -/
theorem cyclic_pairing_difference {R : Type*} [CommRing R] (s t S₁ S₂ S₃ : R) :
    let T := fun a b c : R ↦ S₁^3 - (a+b+c)*S₂*S₁ + cyclicCubic a b c * S₃
    T 0 (-s) (-t) - T (-s) 0 (-t) = s*t*(t-s)*S₃ := by
  dsimp only
  linear_combination S₃ * cyclic_cubic_vandermonde 0 (-s) (-t)

/-! ### Cubic unit family and discriminant arithmetic -/

/-- Companion matrix of f(t) = t^3 + c2 t^2 + c1 t - 1 over any commutative ring R. -/
def cubicCompanion {R : Type*} [CommRing R] (c2 c1 : R) : Fin 3 → Fin 3 → R
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => -c1
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -c2

/-- Linear unit candidate a I + b C_f in the cubic order R[t]/(f(t)). -/
def linearCubicUnit {R : Type*} [CommRing R] (c2 c1 a b : R) : Fin 3 → Fin 3 → R :=
  fun i j => (if i = j then a else 0) + b * cubicCompanion c2 c1 i j

/-- 12. Exact determinant formula for the infinite 2-parameter family of cubic norm-1 units:
det(a I + b C_f) = a^3 - c2 a^2 b + c1 a b^2 + b^3.
Whenever b^3 = 1 and c1 = c2 a b^2 - a^2 b (in O_K for all a, c2 in O_K), det(a I + b C_f) = 1. -/
theorem cubic_parametric_unit_family_det {R : Type*} [CommRing R] (c2 c1 a b : R) :
    matDet3 (linearCubicUnit c2 c1 a b) =
      a ^ 3 - c2 * a ^ 2 * b + c1 * a * b ^ 2 + b ^ 3 := by
  unfold matDet3 linearCubicUnit cubicCompanion
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- Immediate corollary: if b^3 = 1 and c1 = c2 * a * b^2 - a^2 * b, then det(a I + b C_f) = 1. -/
theorem cubic_parametric_unit_family_norm_one {R : Type*} [CommRing R]
    (c2 a b : R) (hb : b ^ 3 = 1) :
    matDet3 (linearCubicUnit c2 (c2 * a * b ^ 2 - a ^ 2 * b) a b) = 1 := by
  rw [cubic_parametric_unit_family_det]
  linear_combination (1 - a ^ 3 + c2 * a ^ 2 * b) * hb

/-- 13. Certified conjugate-field discriminant factorizations disc(Lbar/K) and Gaussian
Gauss-sum closed-form identity for the three S_3 degree-6 fields L_nonab (over Z[omega]),
L_G and L_{G,unram} (over Z[i]), proved over ANY commutative ring R (non-vacuously
instantiating R = Z[omega], Z[i], C). Note wb = -1 - w = conj(w) and -I = conj(I). -/
theorem certified_s3_discriminants_and_gauss_sum {R : Type*} [CommRing R] :
    -- (1) Lbar_nonab over Z[omega] (w^2 + w + 1 = 0, wb = -1 - w):
    --     disc(fbar) = -67 - 48w = (3+w)^2 * (-9-w), norm = 7^2 * 73 = 3577
    (∀ w : R, w ^ 2 + w + 1 = 0 →
      let wb := -1 - w
      (2 * wb) ^ 2 * (-2 - wb) ^ 2 - 4 * (-2 - wb) ^ 3 + 4 * (2 * wb) ^ 3 - 27
        - 18 * (2 * wb) * (-2 - wb) = (3 + w) ^ 2 * (-9 - w))
    ∧ ((-67 : ℤ) ^ 2 - (-67) * (-48) + (-48) ^ 2 = 7 ^ 2 * 73)
    -- (2) Lbar_G over Z[i] (I^2 + 1 = 0):
    --     disc(fbar) = -1 - 32I = (2-I)^2 * (5-4I), norm = 5^2 * 41 = 1025
    ∧ (∀ I : R, I ^ 2 + 1 = 0 →
      I ^ 2 * (1 + I) ^ 2 - 4 * (1 + I) ^ 3 + 4 * I ^ 3 - 27 - 18 * I * (1 + I)
        = (2 - I) ^ 2 * (5 - 4 * I))
    ∧ ((-1 : ℤ) ^ 2 + (-32) ^ 2 = 5 ^ 2 * 41)
    -- (3) Fourth polynomial Lbar_{G,unram} over Z[i] (I^2 + 1 = 0):
    --     disc(fbar) = 15 + 144I = 3*(5+48I), norm = 9 * 17 * 137 = 20961
    ∧ (∀ I : R, I ^ 2 + 1 = 0 →
      (1 - 3 * I) ^ 2 * (-4 - 3 * I) ^ 2 - 4 * (-4 - 3 * I) ^ 3 + 4 * (1 - 3 * I) ^ 3
        - 27 - 18 * (1 - 3 * I) * (-4 - 3 * I)
        = 3 * (5 + 48 * I))
    ∧ ((15 : ℤ) ^ 2 + 144 ^ 2 = 9 * 17 * 137)
    -- (4) Exact Gaussian closed-form algebraic ratio:
    --     G(chi_4)^4 * (16 i) = (2 - i)^3 * 16(1 - 2i) where G(chi_4)^4 = 5(-3 + 4i)
    ∧ (∀ I : R, I ^ 2 + 1 = 0 →
      5 * (-3 + 4 * I) * (16 * I) = (2 - I) ^ 3 * (16 * (1 - 2 * I))) := by
  refine ⟨?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_⟩
  · intro w hw
    dsimp only
    linear_combination (4 * w ^ 2 - 39 * w - 6) * hw
  · intro I hI
    linear_combination (I ^ 2 + 6 * I - 51) * hI
  · intro I hI
    linear_combination (81 * I ^ 2 + 162 * I + 306) * hI
  · intro I hI
    linear_combination (-32 * I ^ 2 + 208 * I - 128) * hI

end Paper6
