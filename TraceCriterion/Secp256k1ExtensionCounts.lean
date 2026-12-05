import TraceCriterion.ExtensionScaleComparison
import TraceCriterion.ExtensionMarkedCounts
import TraceCriterion.Secp256k1ZeroResidue

/-! The two standard marked shapes over all extensions of the secp256k1 field. -/
namespace TraceCriterion.Secp256k1ExtensionCounts

open MarkedScales ExtensionMarkedCounts Secp256k1

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K] {n : ℕ}

omit [Fintype K] [DecidableEq K] [Algebra F K] in
private theorem orbit_iff_cube {z : K} (hz : z ≠ 0) :
    (∃ A : CubeOrbit K, (A.val:K)=z) ↔ ∃ t : K, t^3=z := by
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨v,hv⟩ := A.property
    exact ⟨(v:K),(congrArg Units.val hv).trans hA⟩
  · rintro ⟨t,ht⟩
    have h : t ≠ 0 := by rintro rfl; simp_all
    exact ⟨(powMonoidHom 3 : Kˣ →* Kˣ).rangeRestrict (Units.mk0 t h),ht⟩

omit [Fintype K] [DecidableEq K] in
private theorem seven_ne_zero : (7 : K) ≠ 0 := by
  simpa only [map_ofNat] using (map_ne_zero (algebraMap F K)).mpr (by decide : (7 : F) ≠ 0)

/-- The branch starts occur in exactly the degrees divisible by three. -/
theorem branch_iff_three_dvd (hK : Fintype.card K = p^n) :
    (∃ A : CubeOrbit K, (A.val:K) = -(7:K)) ↔ 3 ∣ n := by
  have H := ExtensionTwistOrder.power_in_extension_iff K (by decide : 0<3)
    (by decide : p=3*((p-1)/3)+1) hK (a:=(7:F)) (by decide)
  rw [seven_cubic_character, ← omega_primitive.eq_orderOf, map_ofNat] at H
  rw [orbit_iff_cube K (neg_ne_zero.mpr (seven_ne_zero K)), ← H]
  constructor <;> rintro ⟨t,ht⟩ <;> exact ⟨-t, by linear_combination -ht⟩

local notation "ι" => algebraMap F K

omit [Fintype K] [DecidableEq K] in
/-- Both distinct standard ratios index cube orbits in every extension. -/
theorem standard_scales_exist :
    (∃ c : CubeOrbit K, (c.val:K)=ι (-1)) ∧ (∃ c : CubeOrbit K, (c.val:K)=ι (5/4)) := by
  have transfer {s : F} (hs : s≠0) (hcu : ∃ t : F, t^3=s) :
      ∃ c : CubeOrbit K, (c.val:K)=ι s := by
    obtain ⟨t,ht⟩ := hcu
    exact (orbit_iff_cube K ((map_ne_zero _).2 hs)).2 ⟨ι t, by rw [← map_pow, ht]⟩
  exact ⟨transfer (by decide) ⟨-1,by ring⟩,transfer (div_ne_zero (by decide) (by decide)) five_fourths_cube⟩

private theorem scale_character (hK : Fintype.card K = p^n) {s : F} (hs : s=-1 ∨ s=5/4) :
    quadraticChar K (ι s) = (-1:ℤ)^n := by
  have ht : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq F K, ZMod.ringChar_zmod_n]; decide
  have hm : quadraticChar K (-1) = (-1:ℤ)^n := by
    rw [quadraticChar_neg_one ht, hK, Nat.cast_pow, map_pow,
      ZMod.χ₄_nat_three_mod_four (by decide : p%4=3)]
  rcases hs with rfl | rfl
  · simpa only [map_neg,map_one] using hm
  obtain ⟨t,ht⟩ := neg_five_square
  have four : (4:F) ≠ 0 := by decide
  have ne : t/2 ≠ 0 := by
    apply div_ne_zero _ (by decide)
    rintro rfl
    exact (by decide : (-5:F) ≠ 0) (by simpa using ht)
  have he : (5/4 : F) = (-1)*(t/2)^2 := by
    rw [div_pow, show (2:F)^2=4 by decide]
    rw [← mul_div_assoc, div_left_inj₀ four]
    linear_combination -ht
  rw [he,map_mul,map_pow,map_mul,quadraticChar_sq_one' ((map_ne_zero _).2 ne),mul_one,map_neg,map_one,hm]

/-- Exact conversion of either standard trace to a nonbranch marked count,
with its three-periodic correction and its sign at infinity. -/
theorem marked_trace_identity (hK : Fintype.card K = p^n) {s : F} (hs : s=-1 ∨ s=5/4)
    (c : CubeOrbit K) (hc : (c.val:K)=ι s) :
    6 * (mixedStarts (7:K) c : ℤ) = (p:ℤ)^n + (-1:ℤ)^n + sexticTrace (7:K) (ι s)
      - (if 3 ∣ n then 6 else 0) := by
  have ht : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq F K, ZMod.ringChar_zmod_n]; decide
  have h₃ : 3 ∣ Fintype.card K-1 := by
    have H := (show p ≡ 1 [MOD 3] by decide).pow n
    simp only [one_pow,Nat.ModEq] at H
    rw [hK]
    omega
  have hne : c ≠ 1 := by
    intro he
    have H : s=1 := (algebraMap F K).injective (hc.symm.trans (he ▸ (map_one ι).symm))
    rcases hs with rfl | rfl
    · exact (by decide : (-1:F) ≠ 1) H
    · exact (by decide : (5:F) ≠ 1*4) ((div_eq_iff (by decide : (4:F) ≠ 0)).mp H)
  rw [six_mul_mixedStarts ht h₃ (seven_ne_zero K) c hne, hc, hK, Nat.cast_pow,
    scale_character K hK hs]
  simp only [branch_iff_three_dvd K hK]

/-- The two actual mixed counts have the same residue modulo the standard
prime at every degree, without a projective trace identity. -/
theorem mixed_residue (hn : 0<n) (hK : Fintype.card K=p^n) {s : F} (hs : s=-1 ∨ s=5/4)
    (c : CubeOrbit K) (hc : (c.val:K)=ι s) :
    ((6 * (mixedStarts (7:K) c : ℤ) - (-1:ℤ)^n + (if 3 ∣ n then 6 else 0) : ℤ) : K) =
      (432420386565659656852420866390673177327:K)^n +
      (-238911465918039986966665730306072050093:K)^n := by
  have H := ExtensionTraceResidue.sexticTrace_eq_sum_powers K (by decide : p=6*((p-1)/6)+1)
    (by decide) hn hK (7:F) s
  rw [StandardCartierPair.standard_coefficients hs] at H
  simp only [map_ofNat, map_add, map_pow, map_neg] at H
  rw [marked_trace_identity K hK hs c hc]
  have zeroK : (p:K)=0 := by simpa only [map_natCast,map_zero] using congrArg ι (ZMod.natCast_self p)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast, zeroK, zero_pow hn.ne', zero_add, Int.cast_neg, Int.cast_one]
  linear_combination H

/-- From the degree-five trace formula at this field, the two nonbranch marked
counts agree as integers at every positive degree. -/
theorem standard_marked_agree (hn : 0<n) (hK : Fintype.card K=p^n)
    (h₅ : ExtensionScaleComparison.FiveFourthsTraceFormula K (7:K))
    (c d : CubeOrbit K) (hc : (c.val:K)=ι (-1)) (hd : (d.val:K)=ι (5/4)) :
    mixedStarts (7:K) c = mixedStarts (7:K) d := by
  have h₅' : ExtensionScaleComparison.FiveFourthsTraceFormula K (ι 7) := by simpa only [map_ofNat] using h₅
  have cmp := ExtensionScaleComparison.points_iff_agreement_degree K (by decide) hn hK
    (by decide : (7:F) ≠ 0) h₅'
  obtain ⟨t,ht⟩ := neg_four_fifths_sixth_power
  have hdiv := (ExtensionTwistOrder.sixth_power_iff_order_dvd K (by decide : 7<p)
    (by decide : p=6*((p-1)/6)+1) hK).mp ⟨ι t, by rw [← map_pow,ht,map_neg,map_div₀,map_ofNat,map_ofNat]⟩
  have h := cmp.mpr (by simp only [show ¬p%3=2 by decide, ite_false]; exact hdiv)
  simp only [map_ofNat] at h
  have M := marked_trace_identity K hK (Or.inl rfl) c hc
  have N := marked_trace_identity K hK (Or.inr rfl) d hd
  simp only [map_neg,map_one,map_div₀,map_ofNat,sexticTrace,h] at M N
  omega

/-- At every degree divisible by three, *every* nonsquare cubed scale,
including scales defined only in the extension, is exactly balanced away from branching. -/
theorem all_nonsquare_scales_balanced (hK : Fintype.card K=p^n) (hd : 3 ∣ n)
    (c : CubeOrbit K) (hχ : quadraticChar K (c.val:K) = -1) :
    sexticTrace (7:K) (c.val:K) = 0 ∧
      6 * (mixedStarts (7:K) c : ℤ) = (p:ℤ)^n - 7 ∧
      2 * mixedStarts (7:K) c + 2 = Nat.card (CubeOrbit K) := by
  obtain ⟨A,hA⟩ := (branch_iff_three_dvd K hK).mpr hd
  obtain ⟨t,ht⟩ := (orbit_iff_cube K (neg_ne_zero.mpr (seven_ne_zero K))).mp ⟨A,hA⟩
  have hcu : ∃ z : K, z^3=7 := ⟨-t, by linear_combination -ht⟩
  have h₂ : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq F K, ZMod.ringChar_zmod_n]; decide
  have h₃ : 3 ∣ Fintype.card K-1 := by
    have H := (show p ≡ 1 [MOD 3] by decide).pow n
    simp only [one_pow,Nat.ModEq] at H
    rw [hK]
    omega
  simpa only [hK,Nat.cast_pow] using balanced_nonsquare_scale h₂ h₃ (seven_ne_zero K) hcu c hχ

/-- Exact integer zero trace for the two standard models in exactly one
residue class of extension degrees. No Jacobian or Weil estimate is assumed. -/
theorem standard_points_eq_card_add_one_iff (hn : 0<n) (hK : Fintype.card K=p^n)
    {s : F} (hs : s=-1 ∨ s=5/4) :
    sexticPoints (7:K) (ι s) = (p:ℤ)^n + 1 ↔ n%6=3 := by
  have count : sexticPoints (7:K) (ι s) = (p:ℤ)^n + 1 ↔ sexticTrace (7:K) (ι s) = 0 := by
    rw [sexticTrace,hK,Nat.cast_pow,sub_eq_zero,eq_comm]
  rw [count]
  refine ⟨Secp256k1ZeroResidue.trace_zero_requires_degree K hn hK hs, ?_⟩
  intro hd
  obtain ⟨c,hc⟩ : ∃ c : CubeOrbit K, (c.val:K)=ι s := by
    rcases hs with rfl|rfl
    · exact (standard_scales_exist K).1
    · exact (standard_scales_exist K).2
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hχ : quadraticChar K (c.val:K) = -1 := by rw [hc,scale_character K hK hs,hodd.neg_one_pow]
  simpa only [hc] using (all_nonsquare_scales_balanced K hK (by omega) c hχ).1

end TraceCriterion.Secp256k1ExtensionCounts
