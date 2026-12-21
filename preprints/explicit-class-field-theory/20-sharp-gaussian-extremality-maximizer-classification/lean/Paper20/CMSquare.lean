module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.Polynomial.Basic
import Paper20.CMSurjective
import Mathlib.Tactic

/-! Square lattices. Rotation by i permutes the lattice, killing the sixth
Eisenstein sum. A fourth-root dilation normalizes the remaining invariant. -/

namespace Paper20
open PeriodPair Complex
noncomputable section


private def latticeScale (L M : PeriodPair) (a : ℂ) (ha : a ≠ 0)
    (h : ∀ z : ℂ, a*z ∈ M.lattice ↔ z ∈ L.lattice) : L.lattice ≃ M.lattice where
  toFun l := ⟨a*l,(h _).mpr l.2⟩
  invFun l := ⟨l/a,(h _).mp (by rw [mul_div_cancel₀ _ ha]; exact l.2)⟩
  left_inv l := Subtype.ext (mul_div_cancel_left₀ _ ha)
  right_inv l := Subtype.ext (mul_div_cancel₀ _ ha)

private lemma G_scale (L M : PeriodPair) (a : ℂ) (ha : a ≠ 0)
    (h : ∀ z : ℂ, a*z ∈ M.lattice ↔ z ∈ L.lattice) (k : ℕ) :
    M.G k = (a^k)⁻¹ * L.G k := by
  rw [PeriodPair.G,PeriodPair.G,← (latticeScale L M a ha h).tsum_eq,← tsum_mul_left]
  congr with l
  change ((a*l)^k)⁻¹ = (a^k)⁻¹ * ((l:ℂ)^k)⁻¹
  rw [mul_pow,mul_inv]

public theorem cm_lattice_i (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    I*z ∈ L.lattice ↔ z ∈ L.lattice := by
  have he : I * L.ω₂ = -L.ω₁ := by rw [hs,← mul_assoc,I_mul_I,neg_one_mul]
  have hi (w : ℂ) (h : w ∈ L.lattice) : I*w ∈ L.lattice := by
    obtain ⟨m,n,rfl⟩ := PeriodPair.mem_lattice.mp h
    refine PeriodPair.mem_lattice.mpr ⟨-n,m,?_⟩
    rw [Int.cast_neg,mul_add,mul_left_comm I (m:ℂ),mul_left_comm I (n:ℂ),he,← hs]
    ring
  refine ⟨fun h => ?_,hi z⟩
  simpa [← mul_assoc,I_mul_I] using neg_mem (hi _ h)

public theorem cm_wp_i (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    ℘[L] (I*z) = -(℘[L] z) := by
  let e := latticeScale L L I I_ne_zero (cm_lattice_i L hs)
  unfold PeriodPair.weierstrassP
  rw [← e.tsum_eq,← tsum_neg]
  congr with l
  change 1/(I*z-I*l)^2-1/(I*l)^2 = -(1/(z-l)^2-1/(l:ℂ)^2)
  rw [← mul_sub,mul_pow,I_sq,mul_pow,I_sq]
  simp only [neg_one_mul,div_neg]
  ring

public theorem cm_deriv_wp_i (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) (z : ℂ) :
    ℘'[L] (I*z) = I * ℘'[L] z := by
  let e := latticeScale L L I I_ne_zero (cm_lattice_i L hs)
  unfold PeriodPair.derivWeierstrassP
  rw [← e.tsum_eq,mul_neg,neg_inj,← tsum_mul_left]
  congr with l
  change 2/(I*z-I*l)^3 = I*(2/(z-l)^3)
  rw [← mul_sub,mul_pow,div_eq_mul_inv,mul_inv,show (I^3)⁻¹ = I by
      apply inv_eq_of_mul_eq_one_right; norm_num [pow_succ]]
  ring

private lemma square_g3 (L : PeriodPair) (hs : L.ω₂ = I * L.ω₁) : L.g₃ = 0 := by
  have hh := G_scale L L I I_ne_zero (cm_lattice_i L hs) 6
  rw [show I^6 = -1 by norm_num [pow_succ],inv_neg,inv_one,neg_one_mul] at hh
  rw [PeriodPair.g₃,CharZero.eq_neg_self_iff.mp hh,mul_zero]

private def dilate (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) : PeriodPair where
  ω₁ := a*L.ω₁
  ω₂ := a*L.ω₂
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro x y he
    apply LinearIndependent.pair_iff.mp L.indep
    rw [real_smul,real_smul] at he ⊢
    apply mul_left_cancel₀ ha
    rw [mul_zero,mul_add,mul_left_comm a (x:ℂ),mul_left_comm a (y:ℂ)]
    exact he

private lemma dilate_lattice (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    a*z ∈ (dilate L a ha).lattice ↔ z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice,PeriodPair.mem_lattice]
  change (∃ m n : ℤ, m * (a*L.ω₁) + n * (a*L.ω₂) = a*z) ↔ _
  apply exists_congr; intro m; apply exists_congr; intro n
  rw [mul_left_comm (m:ℂ) a,mul_left_comm (n:ℂ) a,← mul_add,mul_right_inj' ha]

/-- A complex period pair realizing exactly the Gaussian curve's invariants. -/
public theorem cm_square :
    ∃ L : PeriodPair, L.ω₂ = I * L.ω₁ ∧ L.g₂ = 4 ∧ L.g₃ = 0 := by
  let L : PeriodPair := ⟨1,I,by
    apply LinearIndependent.pair_iff.mpr
    intro x y h
    simpa [Complex.real_smul,Complex.ext_iff] using h⟩
  have hs : L.ω₂ = I * L.ω₁ := (mul_one I).symm
  have h₂ := cm_g2_ne L (square_g3 L hs)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (L.g₂/4) (n:=4) (by decide)
  have hn : a ≠ 0 := by
    intro h
    apply div_ne_zero h₂ (by norm_num : (4:ℂ) ≠ 0)
    rw [← ha,h]; norm_num
  have hm : (dilate L a hn).ω₂ = I * (dilate L a hn).ω₁ := by
    change a*L.ω₂ = I*(a*L.ω₁)
    rw [hs,mul_left_comm]
  refine ⟨dilate L a hn,hm,?_,square_g3 _ hm⟩
  rw [PeriodPair.g₂,G_scale L _ a hn (dilate_lattice L a hn),ha]
  rw [mul_left_comm,← PeriodPair.g₂]
  field_simp

end
end Paper20
