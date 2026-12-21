import Paper20.CMModel

/-! On the eight distinguished points of the Gaussian curve the coordinate
law realizes addition modulo 2+2i. Repeated addition and the CM rotation
therefore compute scalar multiplication for every Gaussian integer. -/
namespace Paper20
open Paper7 Complex
noncomputable section

theorem cm_neg (a : Fin 8) : cmNeg (cmPoint a) = cmPoint (neg8 a) := by
  fin_cases a <;> norm_num [cmNeg,cmPoint,neg8,Complex.ext_iff]

theorem cm_rotate (a : Fin 8) : cmI (cmPoint a) = cmPoint (mul8 4 a) := by
  fin_cases a <;> delta mul8 idx8Mod4 <;> norm_num [cmI,cmPoint,Complex.ext_iff]

set_option maxHeartbeats 8000000 in
theorem cm_add (a b : Fin 8) : cmPlus (cmPoint a) (cmPoint b) = cmPoint (add8 a b) := by
  fin_cases a <;> fin_cases b <;> delta add8 idx8Mod4 <;>
    norm_num [cmPlus,cmPoint,Complex.ext_iff,
    pow_two,Complex.div_re,Complex.div_im,Complex.normSq_apply]

/-- Multiplication by a signed integer, via the actual coordinate law. -/
def cmTimes (n : ℤ) (P : Option (ℂ × ℂ)) : Option (ℂ × ℂ) :=
  let Q := (cmPlus P)^[n.natAbs] none
  if n < 0 then cmNeg Q else Q

/-- Gaussian multiplication, using [i](X,Y) = (−X,iY). -/
def cmScalar (z : GInt) (P : Option (ℂ × ℂ)) : Option (ℂ × ℂ) :=
  cmPlus (cmTimes z.1 P) (cmI (cmTimes z.2 P))

private lemma natural (n : ℕ) (a : Fin 8) :
    (cmPlus (cmPoint a))^[n] none = cmPoint (mul8 (idx8 (n,0)) a) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    have h : ∀ a : Fin 8, mul8 (idx8 (0,0)) a = 0 := by decide
    rw [Nat.cast_zero,h]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,cm_add]
    have he : ((n.succ : ℤ),0) = gadd (1,0) (n,0) := by
      ext <;> simp [gadd,add_comm]
    have h : ∀ x a : Fin 8, add8 a (mul8 x a) = mul8 (add8 1 x) a := by decide
    rw [he,idx8_gadd,h]
    rfl

theorem cm_times (n : ℤ) (a : Fin 8) :
    cmTimes n (cmPoint a) = cmPoint (mul8 (idx8 (n,0)) a) := by
  unfold cmTimes
  rw [natural]
  split
  next hn =>
    rw [cm_neg]
    have he : (n,0) = gneg (n.natAbs,0) := by
      ext <;> simp [gneg, abs_of_neg hn]
    have h : ∀ x a : Fin 8, neg8 (mul8 x a) = mul8 (neg8 x) a := by decide
    conv_rhs => rw [he,idx8_gneg]
    rw [h]
  next hn =>
    rw [show (n.natAbs:ℤ) = n by omega]

theorem cm_scalar (z : GInt) (a : Fin 8) :
    cmScalar z (cmPoint a) = cmPoint (mul8 (idx8 z) a) := by
  have he : z = gadd (z.1,0) (gmul (0,1) (z.2,0)) := by ext <;> simp [gadd,gmul]
  have h : ∀ x y a : Fin 8,
      add8 (mul8 x a) (mul8 4 (mul8 y a)) = mul8 (add8 x (mul8 4 y)) a := by decide
  unfold cmScalar
  rw [cm_times,cm_times,cm_rotate,cm_add,h]
  conv_rhs => rw [he,idx8_gadd,idx8_gmul]
  rfl

theorem cm_generate (z : GInt) : cmScalar z (cmPoint 1) = cmPoint (idx8 z) := by
  have h : ∀ x : Fin 8, mul8 x 1 = x := by decide
  rw [cm_scalar,h]

/-- The annihilator of U is exactly the principal ideal (2+2i). -/
theorem cm_ann (z : GInt) :
    cmScalar z (cmPoint 1) = none ↔ ∃ q : GInt, z = gmul q (2,2) := by
  have h0 (a : Fin 8) : cmPoint a = none ↔ a = 0 := by
    fin_cases a <;> norm_num [cmPoint]
  rw [cm_generate,h0]
  constructor
  · intro hz
    rw [idx8_eq_mod4] at hz
    have hr : ∀ a b : Fin 4, idx8Mod4 a b = 0 →
        (a.val = 0 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 2) := by decide
    have h := hr _ _ hz
    simp only [mod4Fin] at h
    refine ⟨((z.1+z.2)/4,(z.2-z.1)/4),?_⟩
    ext <;> simp only [gmul] <;> omega
  · rintro ⟨q,rfl⟩
    rw [idx8_gmul]
    exact (by decide : ∀ a : Fin 8, mul8 a (idx8 (2,2)) = 0) (idx8 q)

end
end Paper20
