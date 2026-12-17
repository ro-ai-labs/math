import TraceCriterion.Conic
import TraceCriterion.Signs
import TraceCriterion.SplitTrace

open Polynomial

namespace TraceCriterion.Results

theorem sign_sum_eq_card_iff : Targets.SignSumStatement := proveSignSum

theorem character_sum_eq_card_iff : Targets.CharacterSumStatement := proveCharacterSum

theorem product_algebra_trace : Targets.ProductTraceStatement := proveProductTrace

theorem split_quotient_trace : Targets.SplitQuotientTraceStatement := proveSplitQuotientTrace

/-- The quotient trace is the sum of the Euler powers of the evaluations. -/
theorem quotient_character_criterion : Targets.QuotientCharacterStatement := by
  intro p r hp hodd hr hrp x hx g hg
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  rw [← map_pow (AdjoinRoot.mk (Targets.splitPoly x)) g (p / 2),
    split_quotient_trace (ZMod p) r hr x hx (g ^ (p / 2))]
  simpa only [eval_pow] using character_sum_eq_card_iff p r hp hodd hrp (fun i => g.eval (x i)) hg

theorem quotient_character_criterion_half (p r : ℕ) (hp : Nat.Prime p) (hodd : Odd p)
    (hr : 0 < r) (hrp : r < p) (x : Fin r → ZMod p) (hx : Function.Injective x)
    (g : (ZMod p)[X]) (hg : ∀ i, g.eval (x i) ≠ 0) :
    Algebra.trace (ZMod p) (AdjoinRoot (Targets.splitPoly x))
      (AdjoinRoot.mk (Targets.splitPoly x) g ^ ((p - 1) / 2)) = (r : ZMod p) ↔
      ∀ i, ∃ y : ZMod p, y ^ 2 = g.eval (x i) := by
  simpa only [odd_half p hodd] using quotient_character_criterion p r hp hodd hr hrp x hx g hg

theorem six_point_normalized_uniqueness : Targets.SixPointUniquenessStatement :=
  proveSixPointUniqueness

end TraceCriterion.Results
