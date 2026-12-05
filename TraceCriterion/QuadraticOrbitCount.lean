import TraceCriterion.MarkedScales
import Mathlib.RingTheory.Norm.Defs

/-! # The sextic point count modulo twelve over a quadratic extension -/

namespace TraceCriterion.QuadraticOrbitCount

open MarkedScales

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K]

/-- Taking norms of a putative cube root gives a cube root of the square of the
base parameter. Dividing the parameter by that norm gives its cube root. -/
theorem noncube_algebraMap (hK : Fintype.card K = p ^ 2)
    {b : ZMod p} (hb : b ≠ 0) (hn : ¬ ∃ x : ZMod p, x ^ 3 = b) :
    ¬ ∃ x : K, x ^ 3 = algebraMap (ZMod p) K b := by
  have hdim : Module.finrank (ZMod p) K = 2 := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    rwa [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hK
  rintro ⟨x, hx⟩
  have H := congrArg (Algebra.norm (ZMod p) : K →* ZMod p) hx
  rw [map_pow, Algebra.norm_algebraMap, hdim] at H
  apply hn
  refine ⟨b / Algebra.norm (ZMod p) x, ?_⟩
  rw [div_pow, H]
  field_simp

/-- Every nonzero element of the prime field has square image in its quadratic extension. -/
theorem isSquare_algebraMap (hK : Fintype.card K = p ^ 2) (hp : 2 < p)
    {c : ZMod p} (hc : c ≠ 0) : IsSquare (algebraMap (ZMod p) K c) := by
  have hchar : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq (ZMod p) K, ZMod.ringChar_zmod_n]
    omega
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpow : p ^ 2 / 2 = (p - 1) * (m + 1) := by
    have h : p ^ 2 = 2 * ((p-1) * (m+1)) + 1 := by
      rw [hm, Nat.add_sub_cancel]
      ring
    omega
  rw [FiniteField.isSquare_iff hchar ((map_ne_zero (algebraMap (ZMod p) K)).mpr hc), hK, hpow, pow_mul,
    ← map_pow, ZMod.pow_card_sub_one_eq_one hc, map_one, one_pow]

private theorem sq_mod_six (hp : 7 < p) : p ^ 2 % 6 = 1 := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hn : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 h with h | h <;> omega
  have hr : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hr with h | h <;> rw [Nat.pow_mod, h]

variable [DecidableEq K]

/-- At a good prime, the marked sextic with a noncube base parameter and a
nonzero cubed scale has four points modulo twelve over the quadratic field.
The evenness of the marked count supplies the factor of two beyond the six
coming from cubing and the two ordinates in a nonempty affine fiber. -/
theorem points_mod_twelve_of_noncube (hK : Fintype.card K = p ^ 2) (hp : 7 < p)
    {b c : ZMod p} (hb : b ≠ 0) (hn : ¬ ∃ x : ZMod p, x ^ 3 = b)
    (hc : c ≠ 0) (hcube : ∃ t : ZMod p, t ^ 3 = c) :
    sexticPoints (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) % 12 = 4 := by
  obtain ⟨t, ht⟩ := hcube
  have ht0 : t ≠ 0 := by rintro rfl; simp_all
  let t' := Units.mk0 (algebraMap (ZMod p) K t) ((map_ne_zero (algebraMap (ZMod p) K)).mpr ht0)
  let C : CubeOrbit K := (powMonoidHom 3 : Kˣ →* Kˣ).rangeRestrict t'
  have hC : (C.val : K) = algebraMap (ZMod p) K c := by
    change (algebraMap (ZMod p) K t) ^ 3 = _
    rw [← map_pow, ht]
  have hchar : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq (ZMod p) K, ZMod.ringChar_zmod_n]
    omega
  have hq6 : Fintype.card K % 6 = 1 := hK ▸ sq_mod_six hp
  have h3 : 3 ∣ Fintype.card K - 1 := by omega
  have hroot (u : CubeOrbit K) : algebraMap (ZMod p) K b + (u.val : K) ≠ 0 := by
    obtain ⟨v, hv⟩ := u.property
    intro he
    apply noncube_algebraMap K hK hb hn
    refine ⟨-(v : K), ?_⟩
    have hv' : (v : K) ^ 3 = (u.val : K) := congrArg Units.val hv
    linear_combination -he + (-hv')
  have hχ : quadraticChar K (C.val : K) = 1 := by
    rw [hC, quadraticChar_one_iff_isSquare ((map_ne_zero (algebraMap (ZMod p) K)).mpr hc)]
    exact isSquare_algebraMap K hK (by omega) hc
  have h := six_mul_marked (algebraMap (ZMod p) K b) C hchar h3 ((map_ne_zero (algebraMap (ZMod p) K)).mpr hb) hroot
  rw [hχ, sexticTrace, hC] at h
  obtain ⟨m, hm⟩ := marked_even (algebraMap (ZMod p) K b) C
  rw [hm, Nat.cast_add] at h
  omega

/-- The noncube specialization at a split prime. -/
theorem points_mod_twelve (hK : Fintype.card K = p ^ 2) (hp : 7 < p) (_hs : p % 3 = 1)
    {b c : ZMod p} (hb : b ≠ 0) (hn : ¬ ∃ x : ZMod p, x ^ 3 = b)
    (hc : c ≠ 0) (hcube : ∃ t : ZMod p, t ^ 3 = c) :
    sexticPoints (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) % 12 = 4 :=
  points_mod_twelve_of_noncube K hK hp hb hn hc hcube

open Finset

omit [Fintype K] [DecidableEq K] in
private theorem base_cube_orbit {z : ZMod p} (hz : z ≠ 0)
    (hcube : ∃ t : ZMod p, t ^ 3 = z) :
    ∃ U : CubeOrbit K, (U.val : K) = algebraMap (ZMod p) K z := by
  obtain ⟨t, ht⟩ := hcube
  have ht0 : t ≠ 0 := by rintro rfl; simp_all
  let t' := Units.mk0 (algebraMap (ZMod p) K t) ((map_ne_zero _).mpr ht0)
  refine ⟨(powMonoidHom 3 : Kˣ →* Kˣ).rangeRestrict t', ?_⟩
  change (algebraMap (ZMod p) K t) ^ 3 = _
  rw [← map_pow, ht]

private theorem fiber_product {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    fiberSize (s*t) = 2 - 2 * (if ¬ (IsSquare s ↔ IsSquare t) then (1 : ℤ) else 0) := by
  classical
  have sign (v : F) (hv : v ≠ 0) :
      quadraticChar F v = if IsSquare v then 1 else -1 := by
    split_ifs with h
    · exact (quadraticChar_one_iff_isSquare hv).2 h
    · exact quadraticChar_neg_one_iff_not_isSquare.2 h
  rw [fiberSize, quadraticChar_card_sqrts hchar, map_mul, sign _ hs, sign _ ht]
  by_cases h₁ : IsSquare s <;> by_cases h₂ : IsSquare t <;> simp [h₁, h₂]

/-- For a cubed parameter and a nonidentity cubed scale, the two distinct
branch orbits each carry three points, giving the residue ten. -/
theorem points_mod_twelve_of_cube (hK : Fintype.card K = p ^ 2) (hp : 7 < p)
    {b c : ZMod p} (hb : b ≠ 0) (hbcube : ∃ t : ZMod p, t ^ 3 = b)
    (hc : c ≠ 0) (hc1 : c ≠ 1) (hcube : ∃ t : ZMod p, t ^ 3 = c) :
    sexticPoints (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) % 12 = 10 := by
  classical
  let ι := algebraMap (ZMod p) K
  obtain ⟨t, ht⟩ := hbcube
  obtain ⟨A, hA⟩ := base_cube_orbit K (neg_ne_zero.mpr hb)
    (show ∃ v, v ^ 3 = -b from ⟨-t, by rw [← ht]; ring⟩)
  obtain ⟨C, hC⟩ := base_cube_orbit K hc hcube
  change (C.val : K) = ι c at hC
  change (A.val : K) = ι (-b) at hA
  let D := C⁻¹ * A
  let r (u : CubeOrbit K) := ι b + (u.val : K)
  let f (z : K) := fiberSize ((ι b + z) * (ι b + ι c * z))
  have hCD : C * D = A := by simp [D]
  have hC1 : C ≠ 1 := by
    intro he
    apply hc1
    apply ι.injective
    rw [← hC, he, map_one]
    rfl
  have hAD : A ≠ D := by
    intro h
    apply hC1
    apply mul_right_cancel (b := A)
    simpa [← h] using hCD
  have hr (u : CubeOrbit K) : r u = 0 ↔ u = A := by
    change ι b + (u.val : K) = 0 ↔ _
    rw [add_eq_zero_iff_eq_neg', ← map_neg, ← hA]
    exact ⟨fun h => Subtype.ext (Units.ext h), fun h => h ▸ rfl⟩
  have hrC (u : CubeOrbit K) : r (C*u) = 0 ↔ u = D := by
    rw [hr, ← hCD, mul_right_inj]
  have hall (z : ZMod p) : IsSquare (ι z) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact isSquare_algebraMap K hK (by omega) hz
  have hsqA : IsSquare (r (C*A)) := by
    change IsSquare (ι b + (C.val : K) * (A.val : K))
    rw [hC, hA, ← map_mul, ← map_add]
    exact hall _
  have hsqD : IsSquare (r D) := by
    change IsSquare (ι b + (↑C.val⁻¹ : K) * (A.val : K))
    rw [Units.val_inv_eq_inv_val]
    rw [hC, hA, ← map_inv₀, ← map_mul, ← map_add]
    exact hall _
  have hchar : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq (ZMod p) K, ZMod.ringChar_zmod_n]
    omega
  have hzero : fiberSize (0 : K) = 1 := by
    rw [fiberSize, quadraticChar_card_sqrts hchar, quadraticChar_zero]
    norm_num
  let mixed (u : CubeOrbit K) := ¬ (IsSquare (r u) ↔ IsSquare (r (C*u)))
  have term (u : CubeOrbit K) : f (u.val : K) =
      2 - 2 * (if mixed u then 1 else 0) - (if u=A then 1 else 0) - (if u=D then 1 else 0) := by
    have hf : f (u.val : K) = fiberSize (r u * r (C*u)) := by
      change fiberSize ((ι b + _) * (ι b + ι c * _)) =
        fiberSize ((ι b + _) * (ι b + (C.val : K) * _))
      rw [hC]
    rw [hf]
    by_cases h₁ : u=A
    · subst u
      simp [mixed, (hr A).2 rfl, hsqA, hAD, hzero]
    by_cases h₂ : u=D
    · subst u
      simp [mixed, (hrC D).2 rfl, hsqD, hAD.symm, hzero]
    rw [fiber_product hchar (mt (hr u).mp h₁) (mt (hrC u).mp h₂)]
    simp [mixed, h₁, h₂]
  have hmarked : (∑ u, if mixed u then (1:ℤ) else 0) = (marked (ι b) C : ℤ) := by
    rw [sum_boole, marked, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfSum : (∑ u : CubeOrbit K, f (u.val : K)) =
      2 * (Nat.card (CubeOrbit K) : ℤ) - 2 * marked (ι b) C - 2 := by
    simp_rw [term]
    simp only [sum_sub_distrib, ← mul_sum, hmarked]
    simp [Nat.card_eq_fintype_card]
    ring
  have htwo : f 0 = 2 := by
    simp only [f, add_zero, mul_zero, fiberSize, quadraticChar_card_sqrts hchar]
    rw [← sq, quadraticChar_sq_one' ((map_ne_zero ι).mpr hb)]
    norm_num
  have hinf : fiberSize (ι c) = 2 := by
    rw [fiberSize, quadraticChar_card_sqrts hchar,
      (quadraticChar_one_iff_isSquare ((map_ne_zero ι).mpr hc)).2 (hall c)]
    norm_num
  have hq6 : Fintype.card K % 6 = 1 := hK ▸ sq_mod_six hp
  have h3 : 3 ∣ Fintype.card K - 1 := by omega
  have hu := sum_cubes h3 (fun u : CubeOrbit K => f (u.val : K))
  change (∑ x : Kˣ, f ((x : K)^3)) = _ at hu
  change ((∑ x : K, f (x^3)) + fiberSize (ι c)) % 12 = 10
  rw [sum_zero_units (fun x : K => f (x^3)), zero_pow (by decide : 3 ≠ 0),
    htwo, hinf, hu, hfSum, orbit_card h3]
  obtain ⟨m, hm⟩ := marked_even (ι b) C
  rw [hm, Nat.cast_add]
  omega

/-- Two nonidentity cubed scales have the same quadratic-extension point count
modulo twelve for every nonzero parameter. -/
theorem points_mod_twelve_eq (hK : Fintype.card K = p ^ 2) (hp : 7 < p)
    {b c d : ZMod p} (hb : b ≠ 0)
    (hc : c ≠ 0) (hc1 : c ≠ 1) (hcube : ∃ t : ZMod p, t ^ 3 = c)
    (hd : d ≠ 0) (hd1 : d ≠ 1) (hdcube : ∃ t : ZMod p, t ^ 3 = d) :
    sexticPoints (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c) % 12 =
    sexticPoints (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K d) % 12 := by
  by_cases h : ∃ t : ZMod p, t ^ 3 = b
  · rw [points_mod_twelve_of_cube K hK hp hb h hc hc1 hcube,
        points_mod_twelve_of_cube K hK hp hb h hd hd1 hdcube]
  · rw [points_mod_twelve_of_noncube K hK hp hb h hc hcube, points_mod_twelve_of_noncube K hK hp hb h hd hdcube]

end TraceCriterion.QuadraticOrbitCount
