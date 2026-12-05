import TraceCriterion.StandardCollision
import Mathlib.Tactic

/-! The additional equality at p = 37, checked by counting rational ordinates
over the actual finite field. -/
namespace TraceCriterion.MarkedExample

open MarkedScales StandardCollision
private instance : Fact (Nat.Prime 37) := ⟨by decide⟩
private abbrev K := ZMod 37

noncomputable def negScale : CubeOrbit K := cubeScale (-1) (by decide)
noncomputable def otherScale : CubeOrbit K := cubeScale 17 (by decide)

theorem marked_example :
    marked 7 negScale = 8 ∧ marked 7 otherScale = 8 ∧
    sexticPoints (7:K) (-1) = 28 ∧ sexticPoints (7:K) (5/4) = 26 := by
  have hn (u : CubeOrbit K) : 7 + (u.val : K) ≠ 0 := by
    obtain ⟨z,hz⟩ := u.property
    change z^3=u.val at hz
    rw [← hz, Units.val_pow_eq_pow_val]
    exact (by decide +kernel : ∀ x : K, 7+x^3 ≠ 0) z
  have h₃ : 3 ∣ Fintype.card K - 1 := by rw [ZMod.card]; decide
  have h₂ : ringChar K ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h₁ := six_mul_marked (7:K) negScale h₂ h₃ (by decide) hn
  have h₂' := six_mul_marked (7:K) otherScale h₂ h₃ (by decide) hn
  have ha : (negScale.val : K) = -1 := by decide +kernel
  have hb : (otherScale.val : K) = 5/4 := by decide +kernel
  have hca : quadraticChar K (-1) = 1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (by decide +kernel), ZMod.card]; decide +kernel
  have hcb : quadraticChar K (5/4) = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (by decide +kernel), ZMod.card]; decide +kernel
  have hpa : sexticPoints (7:K) (-1) = 28 := by decide +kernel
  have hpb : sexticPoints (7:K) (5/4) = 26 := by decide +kernel
  rw [ha, hca, sexticTrace, hpa, ZMod.card] at h₁
  rw [hb, hcb, sexticTrace, hpb, ZMod.card] at h₂'
  exact ⟨by omega, by omega, hpa, hpb⟩

end TraceCriterion.MarkedExample
