import Paper3.Seven
import Paper3.CMSurjective

/-! Scale a lattice with period ratio τ of discriminant −7 by a square
root of its completed weight-two constant. The same choice normalizes
the invariants of weights four and six. -/
namespace Paper3
open Paper20 Complex
noncomputable section

private lemma independent (τ : ℂ) (ht : τ^2 = τ-2) (ω : ℂ) (hω : ω ≠ 0) :
    LinearIndependent ℝ ![ω,τ*ω] := by
  have hn : τ.im ≠ 0 := by
    intro he
    have hr := congrArg Complex.re ht
    simp [pow_two,he] at hr
    nlinarith [sq_nonneg (2*τ.re-1)]
  refine LinearIndependent.pair_iff.mpr fun x y h => ?_
  rw [real_smul,real_smul,← mul_assoc,← add_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_right hω
  have hy : y = 0 := by simpa [hn] using congrArg Complex.im hz
  simp [hy] at hz
  exact ⟨hz,hy⟩

/-- Indexing by the two integer period coordinates identifies the
Eisenstein series before and after a simultaneous dilation. -/
private lemma scale_series (L M : PeriodPair) (ω : ℂ)
    (h₁ : M.ω₁ = ω*L.ω₁) (h₂ : M.ω₂ = ω*L.ω₂) (k : ℕ) :
    M.G k = (ω^k)⁻¹ * L.G k := by
  rw [PeriodPair.G,PeriodPair.G,← M.latticeEquivProd.symm.toEquiv.tsum_eq,
    ← L.latticeEquivProd.symm.toEquiv.tsum_eq,← tsum_mul_left]
  congr with p
  simp only [LinearEquiv.coe_toEquiv,PeriodPair.latticeEquiv_symm_apply,h₁,h₂]
  rw [mul_left_comm (p.1:ℂ) ω,mul_left_comm (p.2:ℂ) ω,← mul_add,mul_pow,mul_inv]

/-- The normalized periods for y² = x³ − 35x + 98. The two conjugate
period ratios are treated together. -/
theorem seven_periods (τ : ℂ) (ht : τ^2 = τ-2) :
    ∃ L : PeriodPair, L.ω₂ = τ*L.ω₁ ∧ L.g₂ = 140 ∧ L.g₃ = -392 ∧ G L = 1 := by
  let L : PeriodPair := ⟨1,τ*1,independent τ ht 1 one_ne_zero⟩
  obtain ⟨h₂,h₃⟩ := seven_invariants L τ ht rfl
  have hg : G L ≠ 0 := by
    intro hz
    exact cm_g2_ne L (by simpa [hz] using h₃) (by simpa [hz] using h₂)
  let ω := G L ^ (1/2:ℂ)
  have hω : ω^2 = G L := by
    unfold ω
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hn : ω ≠ 0 := fun h => hg (by rw [← hω,h]; norm_num)
  let M : PeriodPair := ⟨ω,τ*ω,independent τ ht ω hn⟩
  have hscale := scale_series L M ω (mul_one ω).symm
    (show τ*ω = ω*(τ*1) by ring)
  have hm₂ : M.g₂ = 140 := by
    rw [PeriodPair.g₂,hscale,mul_left_comm,← PeriodPair.g₂,h₂,
      show ω^4 = (G L)^2 by rw [← hω,← pow_mul]]
    field_simp
  have hm₃ : M.g₃ = -392 := by
    rw [PeriodPair.g₃,hscale,mul_left_comm,← PeriodPair.g₃,h₃,
      show ω^6 = (G L)^3 by rw [← hω,← pow_mul]]
    field_simp
  exact ⟨M,rfl,hm₂,hm₃,seven_G M τ ht rfl hm₂ hm₃⟩

/-- The positively oriented period ratio of the canonical model. -/
theorem seven_model :
    let τ := (1 + (Real.sqrt 7:ℂ)*I)/2
    ∃ L : PeriodPair, L.ω₂ = τ*L.ω₁ ∧ L.g₂ = 140 ∧ L.g₃ = -392 ∧ G L = 1 := by
  apply seven_periods
  have hr : (Real.sqrt 7:ℂ)^2 = 7 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  ring_nf
  rw [hr,I_sq]
  ring

end
end Paper3
