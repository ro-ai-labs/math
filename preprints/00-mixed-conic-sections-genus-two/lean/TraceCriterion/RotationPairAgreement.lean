import Mathlib

namespace TraceCriterion.RotationPairAgreement

/-- On a three-cycle the three adjacent sums cannot satisfy a signed
zero relation unless at least one is a signed vertex value. -/
theorem signed_edge_obstruction {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c : K)
    (h : (a+b)+(b+c)+(c+a)=0 ∨ (a+b)+(b+c)=c+a ∨
         (b+c)+(c+a)=a+b ∨ (c+a)+(a+b)=b+c) :
    a+b = -c ∨ a+b = a ∨ b+c = b ∨ c+a = c := by
  rcases h with h | h | h | h
  · left; apply (mul_left_cancel₀ (NeZero.ne (2 : K))); linear_combination h
  · right; left; apply (mul_left_cancel₀ (NeZero.ne (2 : K))); linear_combination h
  · right; right; left; apply (mul_left_cancel₀ (NeZero.ne (2 : K))); linear_combination h
  · right; right; right; apply (mul_left_cancel₀ (NeZero.ne (2 : K))); linear_combination h

/-- Seven bijective observations per anchor.  The caller supplies the
triple-test implication as a local bound, and the bijective double count. -/
theorem seven_anchor_bound {X : Type*} [Fintype X] (hitCount : ℕ)
    (hits bad : X → ℕ) (localBound : ∀ x, hits x ≤ 2 + bad x)
    (coverCount : ∑ x, hits x = 7 * hitCount)
    (budget : 3 * ∑ x, bad x < Fintype.card X) :
    3 * hitCount < Fintype.card X := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun x _ => localBound x)
  rw [Finset.sum_add_distrib, coverCount] at bound
  simp at bound
  omega

/-- Partition into blocks of eight; the caller identifies the exceptional
triples and supplies both the partition and its local incidence bound. -/
theorem eight_block_bound {B : Type*} [Fintype B] (hitCount : ℕ)
    (hits bad : B → ℕ) (localBound : ∀ b, hits b ≤ 2 + bad b)
    (partitionCount : ∑ b, hits b = hitCount)
    (budget : 3 * ∑ b, bad b < 2 * Fintype.card B) :
    3 * hitCount < 8 * Fintype.card B := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun b _ => localBound b)
  rw [Finset.sum_add_distrib, partitionCount] at bound
  simp at bound
  omega

end TraceCriterion.RotationPairAgreement
