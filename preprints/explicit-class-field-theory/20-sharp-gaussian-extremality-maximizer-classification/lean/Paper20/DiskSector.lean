module

import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
Quantitative count in a sector of the positive quadrant. At height y the
horizontal section has width max(√(R²−y²) − y cot θ, 0). It decreases
from R to zero. On each row the congruence condition costs a bounded
rounding error. Summing the widths costs at most one more row.
-/

namespace Paper20
open Real MeasureTheory

private noncomputable def sectorWidth (R k y : ℝ) : ℝ := max (√(R^2-y^2) - k*y) 0

private lemma sector_decr (R k : ℝ) (hk : 0 ≤ k) :
    AntitoneOn (sectorWidth R k) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hs : x^2 ≤ y^2 := pow_le_pow_left₀ hx hxy 2
  exact max_le_max (sub_le_sub (Real.sqrt_le_sqrt (sub_le_sub_left hs (R^2)))
    (mul_le_mul_of_nonneg_left hxy hk)) le_rfl

private lemma circle_cos (R t : ℝ) (hR : 0 ≤ R) (ht : 0 ≤ t) (hu : t ≤ π/2) :
    √(R^2 - (R*sin t)^2) = R*cos t := by
  have hc : 0 ≤ cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu⟩
  have he : R^2 - (R*sin t)^2 = (R*cos t)^2 := by
    linear_combination -R^2 * Real.sin_sq_add_cos_sq t
  rw [he, Real.sqrt_sq (mul_nonneg hR hc)]

private lemma circle_integral (R θ : ℝ) (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hu : θ ≤ π/2) :
    (∫ y in (0:ℝ)..R*sin θ, √(R^2 - y^2)) = R^2 * (cos θ * sin θ + θ) / 2 := by
  have hs := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := θ) (f := fun t => R*sin t) (f' := fun t => R*cos t)
    (g := fun y => √(R^2-y^2))
    (fun t _ => (Real.hasDerivAt_sin t).const_mul R)
    (by fun_prop) (by fun_prop)
  rw [Real.sin_zero, mul_zero] at hs
  rw [← hs]
  calc
    _ = ∫ t in (0:ℝ)..θ, R^2 * cos t ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hθ] at ht
      simp only [Function.comp_apply, circle_cos R t hR ht.1 (ht.2.trans hu)]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_cos_sq, Real.sin_zero]
      ring

private lemma width_area (R θ T : ℝ) (hR : 0 ≤ R) (hT : R ≤ T)
    (hθ : 0 < θ) (hu : θ ≤ π/2) :
    (∫ y in (0:ℝ)..T, sectorWidth R (cos θ / sin θ) y) = R^2 * θ / 2 := by
  let k := cos θ / sin θ
  let X := R * sin θ
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith [Real.pi_pos], hu⟩
  have hk : 0 ≤ k := div_nonneg hc hs.le
  have hx : 0 ≤ X := mul_nonneg hR hs.le
  have ht : X ≤ T := (mul_le_of_le_one_right hR (Real.sin_le_one θ)).trans hT
  have he : √(R^2-X^2) - k*X = 0 := by
    unfold X k
    rw [circle_cos R θ hR hθ.le hu]
    field_simp
    ring
  have hzero : sectorWidth R k X = 0 := by unfold sectorWidth; rw [he, max_self]
  have hmono := sector_decr R k hk
  have hcont : Continuous (sectorWidth R k) := by unfold sectorWidth; fun_prop
  have tail : (∫ y in X..T, sectorWidth R k y) = 0 := by
    have eq : Set.EqOn (sectorWidth R k) (fun _ => 0) (Set.uIcc X T) := by
      intro y hy
      rw [Set.uIcc_of_le ht] at hy
      exact le_antisymm ((hmono hx (hx.trans hy.1) hy.1).trans hzero.le) (le_max_right _ _)
    rw [intervalIntegral.integral_congr eq]
    simp
  have eq : Set.EqOn (sectorWidth R k) (fun y => √(R^2-y^2) - k*y) (Set.uIcc 0 X) := by
    intro y hy
    rw [Set.uIcc_of_le hx] at hy
    have hsqrt := Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hy.1 hy.2 2) (R^2))
    have hmul := mul_le_mul_of_nonneg_left hy.2 hk
    exact max_eq_left (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (0:ℝ) X) (hcont.intervalIntegrable X T), tail, add_zero,
    intervalIntegral.integral_congr eq, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id]
  unfold X k
  rw [circle_integral R θ hR hθ.le hu]
  field_simp
  ring

private lemma width_sum (R k q b : ℝ) (N : ℕ) (hR : 0 ≤ R) (hk : 0 ≤ k)
    (hq : 0 < q) (hb : 0 ≤ b) (hb' : b ≤ q) :
    |(∑ j ∈ Finset.range N, sectorWidth R k (q*j + b)) -
      (∫ y in (0:ℝ)..q*N, sectorWidth R k y) / q| ≤ R := by
  let f := fun t : ℝ => sectorWidth R k (q*t)
  have hmono := sector_decr R k hk
  have ha : AntitoneOn f (Set.Icc (0:ℝ) (0+N)) := by
    intro x hx y hy hxy
    exact hmono (mul_nonneg hq.le hx.1) (mul_nonneg hq.le hy.1)
      (mul_le_mul_of_nonneg_left hxy hq.le)
  have hu := ha.integral_le_sum
  have hl := ha.sum_le_integral
  simp only [zero_add] at hu hl
  have hi : (∫ t in (0:ℝ)..N, f t) = (∫ y in (0:ℝ)..q*N, sectorWidth R k y) / q := by
    unfold f
    rw [intervalIntegral.integral_comp_mul_left (sectorWidth R k) hq.ne', mul_zero,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [← hi]
  have h1 : (∑ j ∈ Finset.range N, f ((j+1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.range N, sectorWidth R k (q*j + b) := by
    apply Finset.sum_le_sum
    intro j _
    apply hmono (by rw [Set.mem_Ici]; positivity) (by rw [Set.mem_Ici]; positivity)
    push_cast
    linarith
  have h2 : (∑ j ∈ Finset.range N, sectorWidth R k (q*j + b)) ≤
      ∑ j ∈ Finset.range N, f j := by
    apply Finset.sum_le_sum
    intro j _
    exact hmono (show 0 ≤ q*j by positivity) (show 0 ≤ q*j + b by positivity)
      (le_add_of_nonneg_right hb)
  have he := Finset.sum_range_sub (fun i : ℕ => f i) N
  rw [Finset.sum_sub_distrib] at he
  have h0 : f 0 = R := by simp [f, sectorWidth, Real.sqrt_sq hR, hR]
  have hend : 0 ≤ f N := le_max_right _ _
  rw [Nat.cast_zero, h0] at he
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private noncomputable def sectorRow (R k : ℝ) (q a y : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ⌈(max 1 (k*y) - a) / (q:ℝ)⌉
    ⌊(√(R^2-(y:ℝ)^2) - a) / (q:ℝ)⌋).image (fun i : ℤ => (a+q*i, y))

private lemma sectorRow_mem (R k : ℝ) (q a y : ℤ) (hq : 0 < q)
    (ha : 0 ≤ a) (ha' : a < q) (z : ℤ × ℤ) :
    z ∈ sectorRow R k q a y ↔
      z.2 = y ∧ z.1 % q = a ∧ max 1 (k*y) ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ √(R^2-(y:ℝ)^2) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  unfold sectorRow
  simp only [Finset.mem_image, Finset.mem_Icc, Int.ceil_le, Int.le_floor,
    div_le_iff₀ hqr, le_div_iff₀ hqr]
  constructor
  · rintro ⟨i, ⟨hl,hu⟩, rfl⟩
    refine ⟨rfl, (Int.add_mul_emod_self_left a q i).trans (Int.emod_eq_of_lt ha ha'), ?_, ?_⟩ <;>
      (dsimp only; push_cast; linarith)
  · rintro ⟨hy, hr, hl, hu⟩
    have hz : a + q*(z.1/q) = z.1 := by rw [← hr, Int.emod_add_mul_ediv]
    refine ⟨z.1/q, ?_, Prod.ext hz hy.symm⟩
    have he : (a:ℝ) + q*((z.1/q:ℤ):ℝ) = (z.1:ℝ) := by exact_mod_cast hz
    constructor <;> linarith

private lemma sectorRow_card (R k : ℝ) (q a y : ℤ)
    (hq : 0 < q) (hy : 0 < y) (hk : 0 ≤ k) :
    |((sectorRow R k q a y).card : ℝ) - sectorWidth R k y / q| ≤ 2 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hinj : Function.Injective (fun i : ℤ => (a+q*i,y)) := by
    intro i j h
    exact mul_left_cancel₀ hq.ne' (add_left_cancel (congrArg Prod.fst h))
  unfold sectorRow sectorWidth
  rw [Finset.card_image_of_injective _ hinj, Int.card_Icc, ← max_div_div_right hqr.le, zero_div]
  let l := (max 1 (k*y) - a) / (q:ℝ)
  let u := (√(R^2-(y:ℝ)^2) - a) / (q:ℝ)
  have hcard : (((⌊u⌋ + 1 - ⌈l⌉).toNat : ℕ) : ℝ) =
      max ((⌊u⌋ : ℝ) + 1 - ⌈l⌉) 0 := by
    exact_mod_cast Int.toNat_eq_max (⌊u⌋ + 1 - ⌈l⌉)
  rw [hcard]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  have hwidth : (√(R^2-(y:ℝ)^2) - k*y) / (q:ℝ) =
      u - l + (max 1 (k*y) - k*y) / (q:ℝ) := by
    unfold u l
    ring
  have hdiff : 0 ≤ (max 1 (k*y) - k*y) / (q:ℝ) :=
    div_nonneg (sub_nonneg.mpr (le_max_right _ _)) hqr.le
  have hdiff' : (max 1 (k*y) - k*y) / (q:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hqr]
    have hky : 0 ≤ k*y := by positivity
    rcases le_total 1 (k*y) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [hwidth]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one u, Int.ceil_lt_add_one l],
    by linarith [Int.floor_le u, Int.le_ceil l]⟩

private lemma arctan_cut (x y θ : ℝ) (hx : 0 < x)
    (hθ : 0 < θ) (hu : θ ≤ π/2) :
    Real.arctan (y/x) ≤ θ ↔ cos θ / sin θ * y ≤ x := by
  rcases hu.lt_or_eq with h | h
  · have hs := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
    have hd : θ ∈ Set.Ioo (-(π/2)) (π/2) := ⟨by linarith [Real.pi_pos], h⟩
    have ha : Real.arctan (y/x) ∈ Set.Ioo (-(π/2)) (π/2) :=
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    rw [← Real.strictMonoOn_tan.le_iff_le ha hd, Real.tan_arctan, Real.tan_eq_sin_div_cos,
      div_le_div_iff₀ hx (Real.cos_pos_of_mem_Ioo hd), div_mul_eq_mul_div, div_le_iff₀ hs,
      mul_comm y, mul_comm (sin θ)]
  · subst θ
    simpa [hx.le] using (Real.arctan_lt_pi_div_two (y/x)).le

private lemma sectorRow_spec (R θ : ℝ) (q a y : ℤ)
    (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q) (hθ : 0 < θ) (hu : θ ≤ π/2)
    (z : ℤ × ℤ) :
    z ∈ sectorRow R (cos θ / sin θ) q a y ↔
      z.2 = y ∧ z.1 % q = a ∧ 0 < z.1 ∧ ((z.1*z.1+z.2*z.2 : ℤ) : ℝ) ≤ R^2 ∧
        Real.arctan ((z.2:ℝ) / z.1) ≤ θ := by
  rw [sectorRow_mem _ _ _ _ _ hq ha ha', max_le_iff]
  refine and_congr_right (fun hy => and_congr_right fun _ => ?_)
  rw [← hy]
  have hpos : (1:ℝ) ≤ z.1 ↔ 0 < z.1 := by
    exact_mod_cast (show 1 ≤ z.1 ↔ 0 < z.1 by omega)
  rw [hpos]
  by_cases hx : 0 < z.1
  · have hx' : (0:ℝ) < z.1 := by exact_mod_cast hx
    rw [Real.le_sqrt' hx', arctan_cut _ _ _ hx' hθ hu]
    have hn : ((z.1*z.1+z.2*z.2 : ℤ) : ℝ) = (z.1:ℝ)^2 + (z.2:ℝ)^2 := by simp [sq]
    rw [hn, le_sub_iff_add_le]
    tauto
  · simp [hx]

private lemma row_index (q d s : ℤ) (N : ℕ) (hq : 0 < q) (hd : 0 < d) (hd' : d ≤ q)
    (hs : 0 < s) (hu : s ≤ N) (hm : s % q = d % q) :
    ∃ j ∈ Finset.range N, s = d + q * (j:ℤ) := by
  let i := s/q - d/q
  have he : s = d + q*i := by
    unfold i
    rw [mul_sub]
    linarith [Int.emod_add_mul_ediv s q, Int.emod_add_mul_ediv d q]
  have hi : 0 ≤ i := by
    by_contra! h
    have : i ≤ -1 := by omega
    nlinarith
  have hl : i < N := by
    have : i ≤ q*i := by nlinarith
    omega
  exact ⟨i.toNat, Finset.mem_range.mpr (by omega), by rwa [Int.toNat_of_nonneg hi]⟩

private lemma sector_rows (R θ : ℝ) (q a b d : ℤ) (N : ℕ)
    (hR : 0 ≤ R) (hN : R ≤ N) (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q)
    (hd : 0 < d) (hd' : d ≤ q) (hm : d % q = b)
    (hθ : 0 < θ) (hu : θ ≤ π/2) :
    Set.ncard {c : ℤ × ℤ | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
      c.1 % q = a ∧ c.2 % q = b ∧ Real.arctan ((c.2:ℝ) / c.1) ≤ θ} =
    ∑ j ∈ Finset.range N, (sectorRow R (cos θ / sin θ) q a (d+q*(j:ℤ))).card := by
  let row := fun j : ℕ => sectorRow R (cos θ / sin θ) q a (d+q*(j:ℤ))
  have spec (j : ℕ) := sectorRow_spec R θ q a (d+q*(j:ℤ)) hq ha ha' hθ hu
  have eq : {c : ℤ × ℤ | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
      c.1 % q = a ∧ c.2 % q = b ∧ Real.arctan ((c.2:ℝ) / c.1) ≤ θ} =
      ↑((Finset.range N).biUnion row) := by
    ext z
    rw [Set.mem_ofPred, Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx,hy,hz,hxq,hyq,ht⟩
      have hyR : (z.2:ℝ) ≤ R := by
        push_cast at hz
        nlinarith [sq_nonneg (z.1:ℝ)]
      have hyN : z.2 ≤ N := by exact_mod_cast hyR.trans hN
      obtain ⟨j,hj,h⟩ := row_index q d z.2 N hq hd hd' hy hyN (hyq.trans hm.symm)
      exact ⟨j, hj, (spec j z).mpr ⟨h,hxq,hx,hz,ht⟩⟩
    · rintro ⟨j, _, hj⟩
      obtain ⟨h, hxq, hx, hz, ht⟩ := (spec j z).mp hj
      exact ⟨hx, by rw [h]; positivity, hz, hxq, by rw [h, Int.add_mul_emod_self_left, hm], ht⟩
  rw [eq, Set.ncard_coe_finset]
  apply Finset.card_biUnion
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro z hi hj
  have h : d + q*(i:ℤ) = d + q*(j:ℤ) :=
    ((spec i z).mp hi).1.symm.trans ((spec j z).mp hj).1
  have : (i:ℤ) = j := mul_left_cancel₀ hq.ne' (add_left_cancel h)
  omega

/-- Sector discrepancy for a single residue class. The error bound is
uniform in the angle, including the endpoints zero and π/2. -/
public theorem disk_sector (R θ : ℝ) (q a b : ℤ)
    (hR : 1 ≤ R) (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q)
    (hb : 0 ≤ b) (hb' : b < q) (hθ : 0 ≤ θ) (hu : θ ≤ π/2) :
    |((Set.ncard {c : ℤ × ℤ | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
        c.1 % q = a ∧ c.2 % q = b ∧ Real.arctan ((c.2:ℝ) / c.1) ≤ θ} : ℕ) : ℝ)
      - R^2 * θ / (2*(q:ℝ)^2)| ≤ 10*(R+1) := by
  rcases hθ.eq_or_lt with h | hθ
  · subst θ
    have he : {c : ℤ × ℤ | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
        c.1 % q = a ∧ c.2 % q = b ∧ Real.arctan ((c.2:ℝ) / c.1) ≤ 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro c ⟨hx,hy,_,_,_,ht⟩
      exact ht.not_gt (Real.arctan_pos.mpr (by positivity))
    rw [he, Set.ncard_empty]
    simp
    linarith
  let k := cos θ / sin θ
  let N := ⌈R⌉₊
  let d := if b = 0 then q else b
  have hd : 0 < d := by unfold d; split <;> omega
  have hd' : d ≤ q := by unfold d; split <;> omega
  have hm : d % q = b := by unfold d; split <;> simp_all [Int.emod_eq_of_lt hb hb']
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hpos : (0:ℝ) < q := by linarith
  have hN : R ≤ N := Nat.le_ceil _
  have hN' : (N:ℝ) < R+1 := Nat.ceil_lt_add_one (by linarith)
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith [Real.pi_pos], hu⟩
  have hk : 0 ≤ k := div_nonneg hc hs.le
  let row := fun j : ℕ => sectorRow R k q a (d+q*(j:ℤ))
  let f := fun j : ℕ => sectorWidth R k ((q:ℝ)*j+d)
  have err : |(∑ j ∈ Finset.range N, ((row j).card : ℝ)) -
      (∑ j ∈ Finset.range N, f j) / q| ≤ 2*N := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range N, (2:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have h := sectorRow_card R k q a (d+q*(j:ℤ)) hq (by positivity) hk
        push_cast at h
        rw [add_comm (d:ℝ)] at h
        exact h
      _ = _ := by simp [mul_comm]
  have hT : R ≤ (q:ℝ)*N := hN.trans (le_mul_of_one_le_left (by positivity) hqr)
  have hw := width_sum R k q d N (by linarith) hk hpos (by positivity) (by exact_mod_cast hd')
  rw [width_area R θ _ (by linarith) hT hθ hu] at hw
  have herr : |(∑ j ∈ Finset.range N, f j) / q - R^2 * θ / (2*(q:ℝ)^2)| ≤ R := by
    rw [show R^2 * θ / (2*(q:ℝ)^2) = R^2 * θ / 2 / q / q by ring, ← sub_div, abs_div,
      abs_of_pos hpos, div_le_iff₀ hpos]
    exact hw.trans (le_mul_of_one_le_right (by linarith) hqr)
  rw [sector_rows R θ q a b d N (by linarith) hN hq ha ha' hd hd' hm hθ hu,
    Nat.cast_sum]
  exact (abs_sub_le _ _ _).trans ((add_le_add err herr).trans (by linarith))

end Paper20
