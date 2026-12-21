module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Paper20.CMAnalytic
import Mathlib.Tactic

/-! Specialization to the Weierstrass function of a period lattice
with invariants (4,0). The cleared x-coordinate duplication identity
is the only addition law needed for the tangent formula. -/
namespace Paper20
open scoped PeriodPair

/-- At every half-period the derivative is zero, including the
regularized value at a lattice point. -/
public theorem cm_wp_half (L : PeriodPair) (z : ℂ) (hz : 2*z ∈ L.lattice) :
    ℘'[L] z = 0 := by
  have h := L.derivWeierstrassP_sub_coe z ⟨2*z,hz⟩
  change ℘'[L] (z-2*z) = ℘'[L] z at h
  rw [show z-2*z = -z by ring,L.derivWeierstrassP_neg] at h
  linear_combination -h / 2

private lemma tangent (x y u : ℂ) (he : y^2 = 4*x^3 - 4*x)
    (hd : y^2 * u = (x^2 + 1)^2) :
    y ≠ 0 ∧ u = ((3*x^2-1)/y)^2 - 2*x := by
  have hy : y ≠ 0 := by
    rintro rfl
    norm_num at he hd
    have h : x^2 + 1 = 0 := by
      exact sq_eq_zero_iff.mp hd.symm
    have hx : x = 0 := by linear_combination (he + 4*x*h) / 8
    norm_num [hx] at h
  refine ⟨hy,?_⟩
  rw [eq_sub_iff_add_eq,div_pow,eq_div_iff (pow_ne_zero 2 hy),
    add_mul,mul_comm u,hd,he]
  ring

/-- An odd primitive of −℘ has the algebraic tangent correction at
every point outside the half-period lattice. -/
public theorem cm_wp_tangent (L : PeriodPair) (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = 0)
    (hd : ∀ z : ℂ, z ∉ L.lattice → 2*z ∉ L.lattice →
      (℘'[L] z)^2 * ℘[L] (2*z) = (℘[L] z ^ 2 + 1)^2)
    (F : ℂ → ℂ) (hodd : ∀ z, F (-z) = -F z)
    (hdF : ∀ z : ℂ, z ∉ L.lattice → HasDerivAt F (-℘[L] z) z)
    (z : ℂ) (hz : z ∉ L.lattice) (hz2 : 2*z ∉ L.lattice) :
    F (2*z) - 2*F z = (3*(℘[L] z)^2-1)/(℘'[L] z) := by
  let D := {t : ℂ | t ∉ L.lattice ∧ 2*t ∉ L.lattice}
  have ho : IsOpen D := L.isClosed_lattice.isOpen_compl.inter
    (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id'))
  have hc : Dᶜ.Countable := by
    have h : (L.lattice : Set ℂ).Countable := Set.countable_coe_iff.mp
      (Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.symm.toEquiv)
    have h2 := h.preimage (mul_right_injective₀ (by norm_num : (2:ℂ) ≠ 0))
    apply (h.union h2).mono
    intro x hx
    by_contra hbad
    exact hx ⟨fun h₁ => hbad (Or.inl h₁),fun h₂ => hbad (Or.inr h₂)⟩
  have he (t : ℂ) (ht : t ∈ D) :
      ℘'[L] t ^ 2 = 4 * ℘[L] t ^ 3 - 4 * ℘[L] t := by
    rw [L.derivWeierstrassP_sq t ht.1,hg₂,hg₃,sub_zero]
  have hm (t : ℂ) (ht : t ∈ D) := tangent _ _ _ (he t ht) (hd t ht.1 ht.2)
  refine cm_zeta_dup D ℘[L] ℘'[L] F ho hc ?_ (fun t _ => L.weierstrassP_neg t)
    (fun t _ => L.derivWeierstrassP_neg t) hodd ?_ ?_ (fun t ht => (hm t ht).1)
    he (fun t ht => hdF t ht.1) (fun t ht => hdF _ ht.2)
    (fun t ht => (hm t ht).2) z ⟨hz,hz2⟩
  · intro t ht
    simpa [D,mul_neg,L.lattice.neg_mem_iff] using ht
  · intro t ht
    have h := (L.analyticOnNhd_weierstrassP t ht.1).differentiableAt.hasDerivAt
    rwa [L.deriv_weierstrassP] at h
  · exact fun t ht => (L.analyticOnNhd_derivWeierstrassP t ht.1).differentiableAt

end Paper20
