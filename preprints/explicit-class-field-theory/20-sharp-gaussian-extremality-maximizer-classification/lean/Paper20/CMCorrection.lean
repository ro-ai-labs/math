module
public import Paper20.CMCompletion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Paper20.CMSquare
import Mathlib.Tactic

/-! Quarter turns of the square lattice.  Rotation of the series gives the
second quasi-period from the first.  Once the first is normalized by the
Legendre relation, real linearity determines the correction on the plane. -/

namespace Paper20
open PeriodPair Complex
noncomputable section

private def rotateLattice (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) :
    L.lattice ≃ L.lattice where
  toFun l := ⟨I*l,(cm_lattice_i L hs _).mpr l.2⟩
  invFun l := ⟨l/I,(cm_lattice_i L hs _).mp (by rw [mul_div_cancel₀ _ I_ne_zero]; exact l.2)⟩
  left_inv l := Subtype.ext (mul_div_cancel_left₀ _ I_ne_zero)
  right_inv l := Subtype.ext (mul_div_cancel₀ _ I_ne_zero)

public theorem cm_zeta_i (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    cmZeta L (I*z) = -I*cmZeta L z := by
  unfold cmZeta
  rw [← (rotateLattice L hs).tsum_eq,← tsum_mul_left]
  congr with l
  change 1/(I*z-I*l) + 1/(I*l) + I*z/(I*l)^2 =
    -I*(1/(z-l) + 1/(l:ℂ) + z/(l:ℂ)^2)
  rw [← mul_sub,mul_pow,I_sq,neg_one_mul,div_neg]
  simp only [one_div,mul_inv,show I⁻¹ = -I by
    apply inv_eq_of_mul_eq_one_right; simp]
  ring

private lemma basis_decomp (L : PeriodPair) (z : ℂ) :
    ∃ x y : ℝ, x • L.ω₁ + y • L.ω₂ = z := by
  refine ⟨L.basis.repr z 0,L.basis.repr z 1,?_⟩
  simpa [Fin.sum_univ_two] using L.basis.sum_repr z

private lemma correction_basis (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) :
    cmCorrection L L.ω₂ = -I*cmCorrection L L.ω₁ := by
  have hh := cmZeta_add L _ ((cm_lattice_i L hs _).not.mpr L.ω₁_div_two_notMem_lattice)
    ⟨L.ω₂,L.ω₂_mem_lattice⟩
  change cmZeta L (I*(L.ω₁/2) + L.ω₂) =
    cmZeta L (I*(L.ω₁/2)) + cmCorrection L L.ω₂ at hh
  have ht := cmZeta_add L _ L.ω₁_div_two_notMem_lattice ⟨L.ω₁,L.ω₁_mem_lattice⟩
  change cmZeta L (L.ω₁/2 + L.ω₁) =
    cmZeta L (L.ω₁/2) + cmCorrection L L.ω₁ at ht
  rw [hs,← mul_add,cm_zeta_i L hs,cm_zeta_i L hs,ht,← hs] at hh
  linear_combination -hh

public theorem cm_correction_i (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    cmCorrection L (I*z) = -I*cmCorrection L z := by
  obtain ⟨x,y,rfl⟩ := basis_decomp L z
  have he : I * L.ω₂ = -L.ω₁ := by rw [hs,← mul_assoc,I_mul_I,neg_one_mul]
  rw [mul_add,mul_smul_comm,mul_smul_comm,he,← hs]
  simp only [map_add,map_smul,map_neg,correction_basis L hs]
  simp only [real_smul]
  ring_nf
  simp [I_sq,sub_eq_add_neg]


/-- The normalized real-linear correction is a multiple of conjugation. -/
public theorem cm_correction (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁)
    (h : L.ω₁ * cmCorrection L L.ω₁ = (Real.pi : ℂ)) (z : ℂ) :
    cmCorrection L z = (Real.pi : ℂ) * (star z) / (‖L.ω₁‖:ℂ)^2 := by
  have hw : L.ω₁ ≠ 0 := by
    intro he
    exact L.ω₁_div_two_notMem_lattice (by simp [he])
  have hw₁ : cmCorrection L L.ω₁ =
      (Real.pi : ℂ) * star L.ω₁ / (‖L.ω₁‖:ℂ)^2 := by
    rw [star_def,← ofReal_pow,← normSq_eq_norm_sq,← mul_conj,← h]
    have hc := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hw
    field_simp
  obtain ⟨x,y,rfl⟩ := basis_decomp L z
  rw [map_add,map_smul,map_smul,correction_basis L hs,hw₁,hs]
  simp only [real_smul,star_def,map_add,map_mul,conj_I,conj_ofReal]
  ring

end
end Paper20
