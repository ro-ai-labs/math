import TraceCriterion.StandardCount
import TraceCriterion.ThinTracePrimes
import TraceCriterion.ScalePointComparison
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.FieldTheory.Finite.GaloisField

/-! Fixed-field elliptic traces and the small-prime ground-field examples. -/

namespace TraceCriterion.TraceEvaluations

open StandardCount MarkedScales Secp256k1

private theorem unique_trace {t s : ℤ}
    (hd : (p : ℤ) ∣ t+238911465918039986966665730306072050093) (hs : 4*(p:ℤ)=t^2+3*s^2) :
    t = -238911465918039986966665730306072050093 := by
  change 4*(115792089237316195423570985008687907853269984665640564039457584007908834671663 : ℤ) = _ at hs
  have hb : |t| < (10:ℤ)^40 := by
    by_contra! h
    have hh := mul_self_le_mul_self (show (0:ℤ) ≤ 10^40 by decide) h
    nlinarith [sq_abs t, sq_nonneg s]
  have hab := abs_add_le t (238911465918039986966665730306072050093 : ℤ)
  have hb' : (t + 238911465918039986966665730306072050093).natAbs < (p : ℤ).natAbs := by
    zify
    simp only [abs_of_nonneg (Int.natCast_nonneg _)]
    norm_num [p] at hab ⊢
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hb'
  omega

/-- The two elliptic traces used in the count of mixed sixth-root cosets. -/
theorem standard_elliptic_traces :
    SexticTwist.trace (7 : F) = 432420386565659656852420866390673177327 ∧
    SexticTwist.trace (49 : F) = -238911465918039986966665730306072050093 := by
  have ht₇ : SexticTwist.trace (7 : F) = 432420386565659656852420866390673177327 := by
    rw [SexticTwist.trace, points_seven_eq_card (by decide), curve_order]
    decide
  refine ⟨ht₇, ?_⟩
  let k := (p-1)/6
  have hk : p = 6*k+1 := by decide
  have hp : 7 < p := by decide
  have he (z : F) := SexticTwist.trace_mod_six_mul_add_one hp hk z
  have hr : (SexticTwist.trace (49 : F) : F) = (SexticTwist.trace (7 : F) : F) * 7^k := by
    rw [he, he, show (49:F) = 7*7 by decide, mul_pow, mul_assoc]
  have hkr : (7 : F)^k = 55594575648329892869085402983802832744385952214688224221778511981742606582255 := by
    have h : Mathlib.Tactic.Primality.powMod 7 k p =
        55594575648329892869085402983802832744385952214688224221778511981742606582255 := by decide +kernel
    rw [Mathlib.Tactic.Primality.powMod_def] at h
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : F)) h
  rw [ht₇,hkr] at hr
  have hc : ((SexticTwist.trace (49 : F) + 238911465918039986966665730306072050093 : ℤ) : F) = 0 := by
    rw [Int.cast_add, hr]; decide
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
  obtain ⟨s,hs⟩ := ThinTracePrimes.trace_norm_form hp (show 3 ∣ p-1 from ⟨(p-1)/3, by decide⟩)
    (show (49 : F) ≠ 0 by decide)
  exact unique_trace hd hs

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 79) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2791) := ⟨by norm_num⟩

private theorem noncube_of_character {q : ℕ} [Fact q.Prime] {a : ZMod q} (ha : a ≠ 0)
    (h₃ : 3*((q-1)/3) = q-1) (hc : a^((q-1)/3) ≠ 1) (z : ZMod q) : z^3 ≠ a := by
  intro h
  have hz : z ≠ 0 := by rintro rfl; exact ha (by simpa using h.symm)
  apply hc
  rw [← h, ← pow_mul, h₃, ZMod.pow_card_sub_one_eq_one hz]

private def ordinateCount {q : ℕ} [Fact q.Prime] (s : ZMod q) : ℤ :=
  if s=0 then 1 else if s^(q/2)=1 then 2 else 0

private theorem points_by_euler {q : ℕ} [Fact q.Prime] (hq : 2 < q) (b c : ZMod q) :
    sexticPoints b c = (∑ x : ZMod q, ordinateCount ((b+x^3)*(b+c*x^3))) + ordinateCount c := by
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h (s : ZMod q) : fiberSize s = ordinateCount s := by
    rw [fiberSize, quadraticChar_card_sqrts hchar]
    by_cases hz : s=0
    · simp [ordinateCount,hz]
    · rw [quadraticChar_eq_pow_of_char_ne_two hchar hz, ZMod.card]
      simp only [ordinateCount,ite_eq_right hz]
      split_ifs <;> decide
  simp only [sexticPoints, h]

/-- Ground-field counts in the examples with curves distinguished over `F₁₃`, and
in the two collision controls at `37` and `79`. -/
theorem small_point_counts :
    (sexticPoints (7 : ZMod 13) (-1), sexticPoints (7 : ZMod 13) (5/4)) = (16,14) ∧
    (sexticPoints (7 : ZMod 37) (-1), sexticPoints (7 : ZMod 37) (5/4)) = (28,26) ∧
    (sexticPoints (7 : ZMod 79) (-1), sexticPoints (7 : ZMod 79) (5/4)) = (50,76) := by
  simp only [points_by_euler (by decide : 2<13), points_by_euler (by decide : 2<37),
    points_by_euler (by decide : 2<79)]
  decide +kernel

private theorem check_marked {q : ℕ} [Fact q.Prime] (hq : 7 < q) (h₃ : 3 ∣ q-1)
    (hn : ∀ z : ZMod q, z^3 ≠ 7) (c : CubeOrbit (ZMod q)) (n : ℕ) (hnq : n < q)
    (he : (c.val : ZMod q)^(q/2) + (sexticTrace 7 (c.val : ZMod q) : ZMod q) = 6 * (n : ZMod q)) :
    marked 7 c = n := by
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsmall (n : ℕ) (hn : 0 < n) (hlt : n < q) : (n : ZMod q) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hn hlt) ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have hnb (w : CubeOrbit (ZMod q)) : 7+(w.val : ZMod q) ≠ 0 := by
    obtain ⟨z,hz⟩ := w.property
    change z^3 = w.val at hz
    rw [← hz, Units.val_pow_eq_pow_val]
    intro h
    apply hn (-(z : ZMod q))
    linear_combination -h
  have count := congrArg (Int.cast (R := ZMod q)) <| six_mul_marked (7 : ZMod q) c hchar
    (by simpa using h₃) (hsmall 7 (by decide) hq) hnb
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, ZMod.card, ZMod.natCast_self,
    zero_add, quadraticChar_eq_pow_of_char_ne_two' hchar] at count
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).1 (mul_left_cancel₀ (hsmall 6 (by decide) (by omega))
    (count.trans he))).eq_of_lt_of_lt (StandardCollision.marked_lt_prime 7 c h₃) hnq

private theorem check_both {q k : ℕ} [Fact q.Prime] (hq : 7 < q) (hk : q=6*k+1)
    (hn : ∀ z : ZMod q, z^3 ≠ 7) (u v : CubeOrbit (ZMod q))
    (hu : (u.val : ZMod q) = -1) (hv : (v.val : ZMod q) = 5/4) (m n : ℕ) (hm : m < q) (hnq : n < q)
    (B : ZMod q) (hB : ((3*k).choose (2*k) : ZMod q) = B)
    (h₁ : (-1 : ZMod q)^(q/2)+B*((7^2)^k+(-(7^4))^k)=6*m)
    (h₂ : (5/4 : ZMod q)^(q/2)+B*((7^2)^k+(4*7^4/5)^k)=6*n) :
    marked 7 u = m ∧ marked 7 v = n := by
  have hb : (7 : ZMod q) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq) ((ZMod.natCast_eq_zero_iff _ _).1 h)
  obtain ⟨ha,hb'⟩ := StandardCollision.reduced_trace_formulas hq hk hb
  rw [hB] at ha hb'
  exact ⟨check_marked hq (by omega) hn u m hm (by rw [hu,ha]; exact h₁),
    check_marked hq (by omega) hn v n hnq (by rw [hv,hb']; exact h₂)⟩

set_option maxRecDepth 10000 in
/-- The extra equalities of marked counts at 37 and 2791 are `8 = 8` and `450 = 450`,
respectively. Scale representatives are explicit cube roots in each field. -/
theorem finite_marked_exceptions :
    (marked 7 (StandardCollision.cubeScale (-1 : ZMod 37) (by decide)),
      marked 7 (StandardCollision.cubeScale (17 : ZMod 37) (by decide))) = (8,8) ∧
    (marked 7 (StandardCollision.cubeScale (-1 : ZMod 2791) (by decide)),
      marked 7 (StandardCollision.cubeScale (550 : ZMod 2791) (by decide))) = (450,450) := by
  constructor
  · have H := check_both (q:=37) (k:=6) (by decide) (by decide)
      (noncube_of_character (by decide) (by decide) (by decide +kernel))
      (StandardCollision.cubeScale (-1 : ZMod 37) (by decide)) (StandardCollision.cubeScale 17 (by decide))
      (by decide +kernel) (by decide +kernel) 8 8 (by decide) (by decide) 27 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact Prod.ext H.1 H.2
  · have hB : ((3*465).choose (2*465) : ZMod 2791) = 92 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
    have H := check_both (q:=2791) (k:=465) (by decide) (by decide)
      (noncube_of_character (by decide) (by decide) (by decide +kernel))
      (StandardCollision.cubeScale (-1 : ZMod 2791) (by decide)) (StandardCollision.cubeScale 550 (by decide))
      (by decide +kernel) (by decide +kernel) 450 450 (by decide) (by decide) 92 hB
      (by decide +kernel) (by decide +kernel)
    exact Prod.ext H.1 H.2

/-- The quadratic extension of F₇₉ in coordinates `u+vi`, where `i²=-1`. -/
abbrev K79 := QuadraticAlgebra (ZMod 79) (-1) 0

local instance : Fact (∀ r : ZMod 79, r^2 ≠ (-1 : ZMod 79) + 0*r) := ⟨by decide +kernel⟩

local instance : Fintype K79 :=
  Fintype.ofEquiv (ZMod 79 × ZMod 79) (QuadraticAlgebra.equivProd (-1) 0).symm

private theorem card_K79 : Fintype.card K79 = 6241 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1) 0), Fintype.card_prod, ZMod.card]

private theorem fiber_by_norm (x : K79) : fiberSize x = ordinateCount x.norm := by
  have hchar : ringChar K79 ≠ 2 := by
    rw [← Algebra.ringChar_eq (ZMod 79) K79, ZMod.ringChar_zmod_n]; decide
  have hn : algebraMap (ZMod 79) K79 x.norm = x^80 := by
    have H := FiniteField.algebraMap_norm_eq_pow (K := ZMod 79) (x := x)
    have he : Algebra.norm (ZMod 79) x = x.norm := QuadraticAlgebra.det_toLinearMap_eq_norm x
    rw [he, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_K79, ZMod.card] at H
    exact H
  rw [fiberSize, quadraticChar_card_sqrts hchar]
  by_cases hx : x=0
  · simp [hx, ordinateCount]
  have hx' := fun hn0 => hx (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hn0)
  have he : x.norm^(79/2) = 1 ↔ x^(6241/2) = 1 := by
    rw [← (algebraMap (ZMod 79) K79).injective.eq_iff, map_pow, map_one, hn, ← pow_mul]
  rw [quadraticChar_eq_pow_of_char_ne_two hchar hx, card_K79, ordinateCount, ite_eq_right hx']
  by_cases h : x.norm ^ (79 / 2) = 1
  · rw [ite_eq_left (he.mp h),ite_eq_left h]; decide
  · rw [ite_eq_right (mt he.mpr h),ite_eq_right h]; decide

private theorem quadratic_points_by_norm (c : K79) :
    sexticPoints (7 : K79) c = (∑ x : K79, ordinateCount (((7+x^3)*(7+c*x^3)).norm)) + ordinateCount c.norm := by
  simp only [sexticPoints, fiber_by_norm]

private theorem sum_quadratic_coordinates {R : Type*} [Fintype R] (a b : R) [Fintype (QuadraticAlgebra R a b)]
    (f : QuadraticAlgebra R a b → ℤ) : (∑ x, f x) = ∑ u, ∑ v, f ⟨u,v⟩ :=
  (Equiv.sum_comp (QuadraticAlgebra.equivProd a b).symm f).symm.trans
    (Fintype.sum_prod_type _)

private theorem quadratic_points_by_rows (c : K79) :
    sexticPoints (7 : K79) c = (∑ u : ZMod 79, ∑ v : ZMod 79,
      let x : K79 := ⟨u,v⟩
      ordinateCount (((7+x^3)*(7+c*x^3)).norm)) + ordinateCount c.norm := by
  rw [quadratic_points_by_norm, sum_quadratic_coordinates]

private def normArgument (c u v : ZMod 79) : ZMod 79 :=
  let r := u * (u^2 - 3*v^2)
  let s := v * (3*u^2 - v^2)
  ((7+r)^2+s^2)*((7+c*r)^2+(c*s)^2)

private theorem points_by_base_rows (c : ZMod 79) :
    sexticPoints (7 : K79) (QuadraticAlgebra.C c) =
      (∑ u : ZMod 79, ∑ v : ZMod 79, ordinateCount (normArgument c u v)) + ordinateCount (c^2) := by
  have hn (u v : ZMod 79) :
      let x : K79 := ⟨u,v⟩
      ((7+x^3)*(7+QuadraticAlgebra.C c*x^3)).norm = normArgument c u v := by
    dsimp only
    rw [map_mul]
    simp [normArgument, QuadraticAlgebra.norm_def, pow_succ, show (7 : K79).re = 7 by rfl,
      show (7 : K79).im = 0 by rfl]
    ring
  have hc : (QuadraticAlgebra.C c : K79).norm = c^2 := by simp [QuadraticAlgebra.norm_def, sq]
  rw [quadratic_points_by_rows, hc]
  simp_rw [hn]

set_option maxRecDepth 32000 in
/-- The census control at 79 has 6100 rational points over F₇₉² on each sextic,
although the two ground-field counts are 50 and 76. -/
theorem quadratic_points_79 :
    (sexticPoints (7 : K79) (-1), sexticPoints (7 : K79) (5/4)) = (6100,6100) := by
  have h₁ : (-1 : K79) = QuadraticAlgebra.C (-1 : ZMod 79) := by decide +kernel
  have h₂ : (5/4 : K79) = QuadraticAlgebra.C (21 : ZMod 79) := by decide +kernel
  rw [h₁,h₂,points_by_base_rows,points_by_base_rows]
  decide +kernel

end TraceCriterion.TraceEvaluations
