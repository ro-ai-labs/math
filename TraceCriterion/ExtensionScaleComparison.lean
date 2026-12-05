import TraceCriterion.ExtensionTraceResidue
import TraceCriterion.ExtensionTwistOrder
import TraceCriterion.MinusOneDecomposition

/-! Agreement degrees for the two genus-two chart counts. -/

namespace TraceCriterion.ExtensionScaleComparison

open MarkedScales StandardCartierPair

variable {p k n : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod p) K]

local notation "ι" => algebraMap (ZMod p) K

/-- At split primes the residues of the two actual extension-field traces agree
precisely at multiples of the order of the sextic character. -/
theorem split_residue_iff (hp : 7 < p) (hk : p = 6*k+1) (hn : 0 < n)
    (hK : Fintype.card K = p^n) {b : ZMod p} (hb : b ≠ 0) :
    (sexticTrace (ι b) (ι (-1)) : K) = (sexticTrace (ι b) (ι (5/4)) : K) ↔
      orderOf ((-(4/5 : ZMod p))^k) ∣ n := by
  obtain ⟨hl, hne⟩ := lower_coefficient_ratio hp hk hb
  have hu := (upper_coefficient hp hk hb (Or.inl rfl)).trans
    (upper_coefficient hp hk hb (Or.inr rfl)).symm
  rw [ExtensionTraceResidue.sexticTrace_eq_sum_powers K hk hp hn hK,
    ExtensionTraceResidue.sexticTrace_eq_sum_powers K hk hp hn hK,
    (algebraMap (ZMod p) K).injective.eq_iff, hl, hu, add_left_inj, mul_pow,
    orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    exact mul_right_cancel₀ (pow_ne_zero _ hne) (h.symm.trans (one_mul _).symm)
  · intro h
    rw [h, one_mul]

/-- At every other degree the two integer point counts differ, independently
of the Weil bound or the Jacobian decomposition. -/
theorem split_order_dvd_of_points_eq (hp : 7 < p) (hk : p = 6*k+1) (hn : 0 < n)
    (hK : Fintype.card K = p^n) {b : ZMod p} (hb : b ≠ 0)
    (h : sexticPoints (ι b) (ι (-1)) = sexticPoints (ι b) (ι (5/4))) :
    orderOf ((-(4/5 : ZMod p))^k) ∣ n := by
  apply (split_residue_iff K hp hk hn hK hb).mp
  simp only [sexticTrace, h]

/-- The extension-field elliptic trace in terms of actual ordinate fibers. -/
noncomputable def ellipticTrace (z : K) : ℤ :=
  Fintype.card K + 1 - ExtensionTwistOrder.points z

/-- The trace identity coming from the two degree-five covers, at the single
field being compared. The projective isogeny argument in the paper supplies it. -/
def FiveFourthsTraceFormula (b : K) : Prop :=
  sexticTrace b (5/4) = ellipticTrace K (b^2) + ellipticTrace K (4*b^4/5)

private theorem trace_minus_one (h₂ : ringChar K ≠ 2) {b : K} (hb : b ≠ 0) :
    sexticTrace b (-1) = ellipticTrace K (b^2) + ellipticTrace K (-b^4) := by
  rw [MinusOneDecomposition.trace_eq_two_sums h₂ hb]
  simp only [ellipticTrace, ExtensionTwistOrder.points, fiberSize, quadraticChar_card_sqrts h₂,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_eq_add_neg]
  ring

/-- Uniform agreement criterion for actual chart counts. Only the degree-five
trace identity is supplied externally; the other decomposition is a finite sum. -/
theorem points_iff_agreement_degree (hp : 7 < p) (hn : 0 < n) (hK : Fintype.card K = p^n)
    {b : ZMod p} (hb : b ≠ 0) (h₅ : FiveFourthsTraceFormula K (ι b)) :
    sexticPoints (ι b) (-1) = sexticPoints (ι b) (5/4) ↔
      (if p % 3 = 2 then 1 else ExtensionTwistOrder.twistOrder p ((p-1)/6)) ∣ n := by
  haveI : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  have hm := trace_minus_one K (by rw [ringChar.eq K p]; omega) ((map_ne_zero ι).mpr hb)
  have suff (h : ExtensionTwistOrder.points (4*(ι b)^4/5) = ExtensionTwistOrder.points (-(ι b)^4)) :
      sexticPoints (ι b) (-1) = sexticPoints (ι b) (5/4) := by
    unfold FiveFourthsTraceFormula ellipticTrace at h₅
    unfold ellipticTrace at hm
    rw [h] at h₅
    simpa [sexticTrace] using hm.trans h₅.symm
  by_cases hi : p%3=2
  · rw [if_pos hi]
    exact ⟨fun _ => one_dvd _, fun _ => suff (ExtensionTwistOrder.inert_points_eq K hp hi hK _)⟩
  · rw [if_neg hi]
    have hthree : ¬3 ∣ p := by
      intro h
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with h | h <;> omega
    obtain ⟨w, hw⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have hk : p = 6*((p-1)/6)+1 := by omega
    constructor
    · intro he
      apply split_order_dvd_of_points_eq K hp hk hn hK hb
      simpa only [map_neg, map_one, map_div₀, map_ofNat] using he
    · exact fun hd => suff (ExtensionTwistOrder.split_points_eq K hp hk hK _ hd)

end TraceCriterion.ExtensionScaleComparison
