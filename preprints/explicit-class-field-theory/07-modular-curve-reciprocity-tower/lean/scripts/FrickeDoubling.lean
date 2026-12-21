import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# Doubling the class-character columns

Let C be the matrix of coefficients, A the operator on rows and R the
matrix aggregating rows in each block. The first section treats exact
moment identities over a field. In the application, only the products
forming the moments are integral. The lifting argument reduces that one
matrix and uses its determinant to show full rank in characteristic zero.
No reduction of C itself is required.
-/

namespace FrickeDoubling
open Matrix

variable {K F D : Type*} [Field K] [Fintype F] [Fintype D] [DecidableEq D]

/-- Recover the coefficients of the translated columns. -/
def second (c : K) (T : Matrix D D K) (A : Matrix F F K) (R : Matrix D F K) :
    Matrix D F K :=
  c⁻¹ • (T * R - R * A)

/-- A left inverse for the concatenation of C and A C. -/
def recover (c : K) (T : Matrix D D K) (A : Matrix F F K) (R : Matrix D F K) :
    Matrix (D ⊕ D) F K :=
  fromRows (R - T * second c T A R) (second c T A R)

section Moments

variable {c : K} {T : Matrix D D K} {A : Matrix F F K} {R : Matrix D F K}
  {C : Matrix F D K}

theorem left_inverse (hc : c ≠ 0) (h0 : R * C = 1) (h1 : R * (A * C) = T)
    (h2 : R * (A * (A * C)) = T * T - c • (1 : Matrix D D K)) :
    recover c T A R * fromCols C (A * C) = 1 := by
  have zero : second c T A R * C = 0 := by
    rw [second, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h0, h1, Matrix.mul_one, sub_self, smul_zero]
  have one : second c T A R * (A * C) = 1 := by
    rw [second, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, h2, sub_sub_cancel, inv_smul_smul₀ hc]
  rw [recover, fromRows_mul_fromCols, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, zero, one, h0, h1,
      Matrix.mul_zero, Matrix.mul_one, sub_zero, sub_self, fromBlocks_one]

theorem rank (hc : c ≠ 0) (h0 : R * C = 1) (h1 : R * (A * C) = T)
    (h2 : R * (A * (A * C)) = T * T - c • (1 : Matrix D D K)) :
    (fromCols C (A * C)).rank = 2 * Fintype.card D := by
  have lower := rank_mul_le_right (recover c T A R) (fromCols C (A * C))
  rw [left_inverse hc h0 h1 h2, rank_one] at lower
  simpa only [Fintype.card_sum, two_mul] using
    le_antisymm (rank_le_card_width (fromCols C (A * C))) lower

theorem cardinal_bound (hc : c ≠ 0) (h0 : R * C = 1) (h1 : R * (A * C) = T)
    (h2 : R * (A * (A * C)) = T * T - c • (1 : Matrix D D K)) :
    2 * Fintype.card D ≤ Fintype.card F := by
  rw [← rank hc h0 h1 h2]
  exact rank_le_card_height _

end Moments

section Lifting

variable {O k : Type*} [CommRing O] [Field k]
  {i : O →+* K} {j : O →+* k} {B : Matrix (D ⊕ D) (D ⊕ D) O}
  {c : k} {T : Matrix D D k} {A : Matrix F F K} {R : Matrix D F K}
  {C : Matrix F D K}

/-- The Schur complement of the reduced moments is minus c times the identity. -/
theorem reduced_det (hred : j.mapMatrix B =
    fromBlocks 1 T T (T * T - c • (1 : Matrix D D k))) :
    j B.det = (-c) ^ Fintype.card D := by
  rw [j.map_det, hred, det_fromBlocks_one₁₁, sub_right_comm, sub_self,
    zero_sub, ← neg_smul, det_smul, det_one, mul_one]

/-- Only the block moment matrix must be integral. -/
theorem lifted_rank (hi : Function.Injective i) (hc : c ≠ 0)
    (hint : fromRows R (R * A) * fromCols C (A * C) = i.mapMatrix B)
    (hred : j.mapMatrix B = fromBlocks 1 T T (T * T - c • (1 : Matrix D D k))) :
    (fromCols C (A * C)).rank = 2 * Fintype.card D := by
  have hdet : (i.mapMatrix B).det ≠ 0 := by
    rw [← i.map_det, ← map_zero i]
    apply hi.ne
    intro h
    have hne : j B.det ≠ 0 := by
      rw [reduced_det hred]
      exact pow_ne_zero _ (neg_ne_zero.mpr hc)
    exact hne (by rw [h, map_zero])
  have lower := rank_mul_le_right (fromRows R (R * A)) (fromCols C (A * C))
  rw [hint, rank_of_det_ne_zero hdet] at lower
  simpa only [Fintype.card_sum, two_mul] using
    le_antisymm (rank_le_card_width (fromCols C (A * C))) lower

theorem lifted_cardinal_bound (hi : Function.Injective i) (hc : c ≠ 0)
    (hint : fromRows R (R * A) * fromCols C (A * C) = i.mapMatrix B)
    (hred : j.mapMatrix B = fromBlocks 1 T T (T * T - c • (1 : Matrix D D k))) :
    2 * Fintype.card D ≤ Fintype.card F := by
  rw [← lifted_rank hi hc hint hred]
  exact rank_le_card_height _

end Lifting

/-- A nonzero Hankel determinant forces distinct values even when the
weights have zero total mass. -/
theorem two_values_of_det (a w : F → K)
    (hne : (∑ i, w i) * (∑ i, w i * a i ^ 2) ≠ (∑ i, w i * a i) ^ 2) :
    ∃ i j, w i ≠ 0 ∧ w j ≠ 0 ∧ a i ≠ a j := by
  by_contra fail
  apply hne
  rw [sq (∑ i, w i * a i), Finset.sum_mul_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : w i = 0
  · simp [hi]
  by_cases hj : w j = 0
  · simp [hj]
  have h : a i = a j := by
    by_contra hij
    exact fail ⟨i, j, hi, hj, hij⟩
  rw [h]
  ring

theorem two_values (a w : F → K) (t c : K) (hc : c ≠ 0)
    (h0 : ∑ i, w i = 1) (h1 : ∑ i, w i * a i = t)
    (h2 : ∑ i, w i * a i ^ 2 = t ^ 2 - c) :
    ∃ i j, w i ≠ 0 ∧ w j ≠ 0 ∧ a i ≠ a j := by
  apply two_values_of_det
  rw [h0, h1, h2, one_mul, Ne, sub_eq_self]
  exact hc

omit [Fintype D] [DecidableEq D] in
/-- Both witnesses belong to the requested row
block and have a nonzero coefficient in its matching column. -/
theorem matching_support_of_det [DecidableEq F] (a : F → K)
    (R : Matrix D F K) (C : Matrix F D K) (d : D)
    (hne : (R * C) d d * (R * (diagonal a * (diagonal a * C))) d d ≠
      (R * (diagonal a * C)) d d ^ 2) :
    ∃ i j, R d i ≠ 0 ∧ C i d ≠ 0 ∧ R d j ≠ 0 ∧ C j d ≠ 0 ∧ a i ≠ a j := by
  let w (i : F) := R d i * C i d
  have m1 : ∑ i, w i * a i = (R * (diagonal a * C)) d d := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [diagonal_mul, w]
    ring
  have m2 : ∑ i, w i * a i ^ 2 = (R * (diagonal a * (diagonal a * C))) d d := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [diagonal_mul, w]
    ring
  rw [← m1, ← m2] at hne
  obtain ⟨i, j, hi, hj, hij⟩ := two_values_of_det a w hne
  exact ⟨i, j, left_ne_zero_of_mul hi, right_ne_zero_of_mul hi,
    left_ne_zero_of_mul hj, right_ne_zero_of_mul hj, hij⟩

theorem matching_support [DecidableEq F] (a : F → K) (t : D → K)
    (R : Matrix D F K) (C : Matrix F D K) (c : K) (hc : c ≠ 0)
    (h0 : R * C = 1) (h1 : R * (diagonal a * C) = diagonal t)
    (h2 : R * (diagonal a * (diagonal a * C)) = diagonal t * diagonal t -
      c • (1 : Matrix D D K)) (d : D) :
    ∃ i j, R d i ≠ 0 ∧ C i d ≠ 0 ∧ R d j ≠ 0 ∧ C j d ≠ 0 ∧ a i ≠ a j := by
  apply matching_support_of_det
  rw [h0, h1, h2, diagonal_mul_diagonal]
  simpa only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
    one_apply_eq, mul_one, one_mul, sq, Ne, sub_eq_self] using hc

/-- In the diagonal case each matching two-by-two minor of the integral
matrix has nonzero reduction, so the support statement also lifts. -/
theorem lifted_matching_support [DecidableEq F] {O k : Type*} [CommRing O] [Field k]
    {i : O →+* K} {j : O →+* k} {B : Matrix (D ⊕ D) (D ⊕ D) O}
    {c : k} {t : D → k} {a : F → K} {R : Matrix D F K} {C : Matrix F D K}
    (hi : Function.Injective i) (hc : c ≠ 0)
    (hint : fromRows R (R * diagonal a) * fromCols C (diagonal a * C) = i.mapMatrix B)
    (hred : j.mapMatrix B = fromBlocks 1 (diagonal t) (diagonal t)
      (diagonal t * diagonal t - c • (1 : Matrix D D k))) (d : D) :
    ∃ u v, R d u ≠ 0 ∧ C u d ≠ 0 ∧ R d v ≠ 0 ∧ C v d ≠ 0 ∧ a u ≠ a v := by
  have minor : B (.inl d) (.inl d) * B (.inr d) (.inr d) ≠ B (.inl d) (.inr d) ^ 2 := by
    intro heq
    have bad := congrArg j heq
    rw [map_mul, map_pow] at bad
    change (j.mapMatrix B) (.inl d) (.inl d) * (j.mapMatrix B) (.inr d) (.inr d) =
      (j.mapMatrix B) (.inl d) (.inr d) ^ 2 at bad
    rw [hred, fromBlocks_apply₁₁, fromBlocks_apply₂₂, fromBlocks_apply₁₂,
      diagonal_mul_diagonal] at bad
    simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      one_apply_eq, mul_one, one_mul, sq, sub_eq_self] at bad
    exact hc bad
  have good := hi.ne minor
  rw [map_mul, map_pow] at good
  change (i.mapMatrix B) (.inl d) (.inl d) * (i.mapMatrix B) (.inr d) (.inr d) ≠
    (i.mapMatrix B) (.inl d) (.inr d) ^ 2 at good
  rw [← hint, fromRows_mul_fromCols, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
    fromBlocks_apply₁₂, Matrix.mul_assoc] at good
  exact matching_support_of_det a R C d good

#print axioms FrickeDoubling.left_inverse
#print axioms FrickeDoubling.rank
#print axioms FrickeDoubling.cardinal_bound
#print axioms FrickeDoubling.reduced_det
#print axioms FrickeDoubling.lifted_rank
#print axioms FrickeDoubling.lifted_cardinal_bound
#print axioms FrickeDoubling.two_values_of_det
#print axioms FrickeDoubling.two_values
#print axioms FrickeDoubling.matching_support_of_det
#print axioms FrickeDoubling.matching_support
#print axioms FrickeDoubling.lifted_matching_support

end FrickeDoubling
