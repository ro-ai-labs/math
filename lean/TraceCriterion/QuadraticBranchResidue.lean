import TraceCriterion.QuadraticOrbitCount
import TraceCriterion.FrobeniusBlocks

/-! Congruences for the second trace at arbitrary nonidentity scales. -/

namespace TraceCriterion.QuadraticBranchResidue

open Finset MarkedScales QuadraticOrbitCount

variable {p : ℕ} [Fact p.Prime]

/-- The indicator of cubes in the prime field. -/
noncomputable def cubeIndicator (z : ZMod p) : ℤ :=
  if ∃ t : ZMod p, t ^ 3 = z then 1 else 0

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]

/-- Each nonempty cubic branch fiber has three abscissae. Taking norms detects
its nonemptiness over the prime field. -/
private theorem branch_sum (hK : Fintype.card K = p ^ 2)
    (h3 : 3 ∣ Fintype.card K - 1) {z : ZMod p} (hz : z ≠ 0) :
    (∑ x : K, if x^3 = -algebraMap (ZMod p) K z then (1 : ℤ) else 0) =
      3 * cubeIndicator z := by
  classical
  let ι := algebraMap (ZMod p) K
  let f (u : CubeOrbit K) : ℤ := if (u.val : K) = -ι z then 1 else 0
  have hn : (0 : K) ≠ -ι z := Ne.symm (neg_ne_zero.mpr ((map_ne_zero ι).mpr hz))
  change (∑ x : K, if x^3 = -ι z then (1 : ℤ) else 0) = _
  rw [sum_zero_units (fun x : K => if x^3 = -ι z then (1 : ℤ) else 0)]
  simp only [zero_pow (by decide : 3 ≠ 0), ite_eq_right hn, zero_add]
  have hu := sum_cubes h3 f
  change (∑ x : Kˣ, if (x : K)^3 = -ι z then (1 : ℤ) else 0) = _ at hu
  rw [hu]
  congr 1
  by_cases h : ∃ t : ZMod p, t^3 = z
  · obtain ⟨t, ht⟩ := h
    have ht0 : t ≠ 0 := by rintro rfl; simp_all
    let a := Units.mk0 (-ι t) (neg_ne_zero.mpr ((map_ne_zero ι).mpr ht0))
    let u := (powMonoidHom 3 : Kˣ →* Kˣ).rangeRestrict a
    have hv : (u.val : K) = -ι z := by
      change (-ι t)^3 = _
      rw [← ht, map_pow]
      ring
    have he (v : CubeOrbit K) : f v = if v = u then 1 else 0 := by
      have hh : (v.val : K) = -ι z ↔ v = u := by
        rw [← hv]
        exact ⟨fun h => Subtype.ext (Units.ext h), fun h => h ▸ rfl⟩
      simp only [f, hh]
    simp [he, cubeIndicator, show ∃ t : ZMod p, t^3 = z from ⟨t, ht⟩]
  · have hn := noncube_algebraMap K hK hz h
    have he (v : CubeOrbit K) : f v = 0 := by
      apply ite_eq_right
      intro hv
      obtain ⟨w, hw⟩ := v.property
      have hw' : (w : K)^3 = (v.val : K) := congrArg Units.val hw
      apply hn
      refine ⟨-(w : K), ?_⟩
      change (v.val : K) = -ι z at hv
      change (-(w : K))^3 = ι z
      linear_combination -hw' - hv
    simp [he, cubeIndicator, h]

/-- Every abscissa at which the branch polynomial is a nonsquare is paired
with a distinct Frobenius conjugate. -/
private theorem nonsquares_even (hK : Fintype.card K = p ^ 2) (hp : 2 < p)
    (b c : ZMod p) :
    let ι := algebraMap (ZMod p) K
    2 ∣ (univ.filter (fun x : K => ¬ IsSquare ((ι b + x^3)*(ι b + ι c*x^3)))).card := by
  classical
  let ι := algebraMap (ZMod p) K
  let f (x : K) := (ι b + x^3)*(ι b + ι c*x^3)
  let S := univ.filter (fun x : K => ¬IsSquare (f x))
  let σ := FiniteField.frobeniusAlgHom (ZMod p) K
  have invol (x : K) : σ (σ x) = x := by
    change (x ^ Fintype.card (ZMod p)) ^ Fintype.card (ZMod p) = x
    rw [ZMod.card, ← pow_mul, ← sq, ← hK, FiniteField.pow_card]
  have comm (x : K) : σ (f x) = f (σ x) := by
    simp only [f, map_mul, map_add, map_pow, ι, AlgHom.commutes]
  have maps (x : K) (hx : x ∈ S) : σ x ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
    intro h
    apply hx
    rw [← invol x, ← comm]
    exact h.map σ
  have free (x : K) (hx : x ∈ S) : σ x ≠ x := by
    intro he
    obtain ⟨a, rfl⟩ := Results.frobenius_fixed_in_base he
    have h := (mem_filter.mp hx).2
    apply h
    change IsSquare ((ι b + (ι a)^3)*(ι b + ι c*(ι a)^3))
    rw [← map_pow, ← map_mul, ← map_add, ← map_add, ← map_mul]
    by_cases hz : (b+a^3)*(b+c*a^3) = 0
    · simp [hz]
    · exact isSquare_algebraMap K hK hp hz
  have hsum : ∑ _x ∈ S, (1 : ZMod 2) = 0 :=
    sum_involution (fun x _ => σ x) (fun _ _ => by decide)
      (fun x hx _ => free x hx) maps (fun x _ => invol x)
  have hc : (S.card : ZMod 2) = 0 := by simpa using hsum
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

/-- The integer second trace modulo three and four, with the two branch
indicators evaluated in the prime field. -/
theorem trace_congruences (hK : Fintype.card K = p^2) (hp : 7 < p) (hs : p % 3 = 1)
    {b c : ZMod p} (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    let t := sexticTrace (algebraMap (ZMod p) K b) (algebraMap (ZMod p) K c)
    t ≡ 1 [ZMOD 3] ∧ t ≡ 3 * (cubeIndicator b + cubeIndicator (b/c)) - 2 * (p : ℤ) [ZMOD 4] := by
  classical
  let ι := algebraMap (ZMod p) K
  let g (u : K) := (ι b+u)*(ι b+ι c*u)
  have hchar : ringChar K ≠ 2 := by
    rw [← Algebra.ringChar_eq (ZMod p) K, ZMod.ringChar_zmod_n]
    omega
  have hq : Fintype.card K % 3 = 1 := by rw [hK, Nat.pow_mod, hs]
  have h3 : 3 ∣ Fintype.card K - 1 := by omega
  have hInf : fiberSize (ι c) = 2 := by
    rw [fiberSize, quadraticChar_card_sqrts hchar,
      (quadraticChar_one_iff_isSquare ((map_ne_zero ι).mpr hc)).2 (isSquare_algebraMap K hK (by omega) hc)]
    norm_num
  have hzero : fiberSize (g 0) = 2 := by
    simp only [g, add_zero, mul_zero, fiberSize, quadraticChar_card_sqrts hchar]
    rw [← sq, quadraticChar_sq_one' ((map_ne_zero ι).mpr hb)]
    norm_num
  change ((Fintype.card K : ℤ)+1-((∑ x : K, fiberSize (g (x^3)))+fiberSize (ι c))) ≡ 1 [ZMOD 3] ∧
    ((Fintype.card K : ℤ)+1-((∑ x : K, fiberSize (g (x^3)))+fiberSize (ι c))) ≡ _ [ZMOD 4]
  rw [hInf]
  constructor
  · have hu := sum_cubes h3 (fun u : CubeOrbit K => fiberSize (g (u.val : K)))
    change (∑ x : Kˣ, fiberSize (g ((x : K)^3))) = _ at hu
    rw [sum_zero_units (fun x : K => fiberSize (g (x^3))), zero_pow (by decide : 3 ≠ 0), hzero, hu]
    unfold Int.ModEq
    omega
  · have hc' := (map_ne_zero ι).mpr hc
    have hab : -ι b ≠ -ι (b/c) := by
      intro h
      have H := ι.injective (neg_injective h)
      have := (eq_div_iff hc).mp H
      exact hc1 (mul_left_cancel₀ hb (by simpa using this : b*c=b*1))
    have hg (u : K) : g u = 0 ↔ u = -ι b ∨ u = -ι (b/c) := by
      dsimp only [g]
      rw [mul_eq_zero, add_eq_zero_iff_eq_neg', add_eq_zero_iff_eq_neg',
        map_div₀, ← neg_div, eq_div_iff hc', mul_comm u]
    let bad (x : K) : ℤ := if ¬IsSquare (g (x^3)) then 1 else 0
    have term (x : K) : fiberSize (g (x^3)) =
        2 - 2*bad x - (if x^3 = -ι b then 1 else 0) - (if x^3 = -ι (b/c) then 1 else 0) := by
      rw [fiberSize, quadraticChar_card_sqrts hchar]
      by_cases h₁ : x^3 = -ι b
      · have h₂ : x^3 ≠ -ι (b/c) := fun h => hab (h₁.symm.trans h)
        have H := (hg _).mpr (Or.inl h₁)
        rw [ite_eq_left h₁, ite_eq_right h₂]
        simp [bad, H]
      by_cases h₂ : x^3 = -ι (b/c)
      · have H := (hg _).mpr (Or.inr h₂)
        rw [ite_eq_right h₁, ite_eq_left h₂]
        simp [bad, H]
      have H : g (x^3) ≠ 0 := fun h => ((hg _).mp h).elim h₁ h₂
      rw [ite_eq_right h₁, ite_eq_right h₂]
      by_cases h : IsSquare (g (x^3))
      · simp [bad, h, (quadraticChar_one_iff_isSquare H).mpr h]
      · simp [bad, h, quadraticChar_neg_one_iff_not_isSquare.mpr h]
    have hbad : (∑ x : K, bad x) = ((univ.filter (fun x : K => ¬ IsSquare (g (x^3)))).card : ℤ) :=
      sum_boole _ _
    obtain ⟨m, hm⟩ := nonsquares_even K hK (by omega) b c
    change (univ.filter (fun x : K => ¬ IsSquare (g (x^3)))).card = 2*m at hm
    simp_rw [term]
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, hbad, hm,
      branch_sum K hK h3 hb, branch_sum K hK h3 (div_ne_zero hb hc)]
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    obtain ⟨r, hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have hq4 : Fintype.card K % 4 = 1 := by
      rw [hK, hr, show (2*r+1)^2 = 4*(r^2+r)+1 by ring]
      omega
    unfold Int.ModEq
    omega

end TraceCriterion.QuadraticBranchResidue
