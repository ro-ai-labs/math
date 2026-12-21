import Paper20.AngularFive
import Paper20.AngularUpper
import Paper20.DirectionalAttainment

/-!
For moduli away from the intersection of the two primes over five, the
angular approximation has two possibilities. Folding into the first
quadrant reduces the distinction to divisibility by 1−2i.
-/

namespace Paper20
open Paper7

noncomputable def diskPQ (c : GInt) : ℝ :=
  let x := |(c.1 : ℝ)|
  let y := |(c.2 : ℝ)|
  if (|c.1|-2*|c.2|)%5 ≠ 0 then max (4*x+2*y) (5*y)/20
  else max (max |4*x-2*y| (3*x+y)) (5*y)/20

private lemma pq_basic (c : GInt) :
    let x := |(c.1 : ℝ)|
    let y := |(c.2 : ℝ)|
    let h := 20*diskPQ c
    3*x+y ≤ h ∧ 5*y ≤ h ∧ |4*x-2*y| ≤ h ∧
      ((|c.1|-2*|c.2|)%5 ≠ 0 → 4*x+2*y ≤ h) := by
  have hx := abs_nonneg (c.1 : ℝ)
  have hy := abs_nonneg (c.2 : ℝ)
  unfold diskPQ
  dsimp only
  split
  · have h := le_max_left (4*|(c.1 : ℝ)|+2*|(c.2 : ℝ)|) (5*|(c.2 : ℝ)|)
    have h' := le_max_right (4*|(c.1 : ℝ)|+2*|(c.2 : ℝ)|) (5*|(c.2 : ℝ)|)
    refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, fun _ => by linarith⟩
  · rename_i h
    rw [mul_div_cancel₀ _ (by norm_num : (20 : ℝ) ≠ 0)]
    exact ⟨(le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
      (le_max_left _ _).trans (le_max_left _ _), fun k => (h k).elim⟩

private lemma pq_radius (c : GInt) :
    3 * Real.sqrt (gnorm c : ℝ) ≤ 20 * diskPQ c := by
  obtain ⟨h1,h2,_⟩ := pq_basic c
  have hx := abs_nonneg (c.1 : ℝ)
  have hy := abs_nonneg (c.2 : ℝ)
  have hn : Real.sqrt (gnorm c : ℝ)^2 = |(c.1 : ℝ)|^2 + |(c.2 : ℝ)|^2 := by
    rw [Real.sq_sqrt (by exact_mod_cast gnorm_nonneg c)]
    simp [gnorm, sq]
  apply le_of_sq_le_sq _ (by linarith)
  have h3 := mul_self_le_mul_self hx (show |(c.1 : ℝ)| ≤ (20*diskPQ c-|(c.2 : ℝ)|)/3 by linarith)
  nlinarith only [hn, h3, mul_nonneg hy (sub_nonneg.mpr h2)]

private lemma pq_direct (c w : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (hw : w = (-1,2) ∨ w = (-1,-2) ∨ w = (-2,1)) (hd : ¬ GDiv w (angularFold c)) :
    |(((angularVector w).1 : ℝ)*|(c.1 : ℝ)| + ((angularVector w).2 : ℝ)*|(c.2 : ℝ)|)| ≤
        20*(diskMax c + 5) := by
  have he : ¬ GDiv (angularReflect c w) c := by
    rwa [← angular_fold_div, angular_reflect_twice]
  have hw5 : gnorm (angularReflect c w) = 5 := by
    rw [angular_reflect_norm]; rcases hw with rfl | rfl | rfl <;> decide
  have hb := disk_direct c _ hc hN (.inl hw5) he
  change |((c.1*(angularVector (angularReflect c w)).1 +
    c.2*(angularVector (angularReflect c w)).2 : ℤ) : ℝ)| / _ ≤ _ at hb
  rw [angular_fold_dot, hw5] at hb
  have h : angularReflect c (angularVector (angularReflect c w)) = angularVector w ∨
      angularReflect c (angularVector (angularReflect c w)) = gneg (angularVector w) := by
    unfold angularReflect
    split
    · exact .inl rfl
    · rcases hw with rfl | rfl | rfl <;> decide
  norm_num at hb
  rcases h with h | h <;> rw [h] at hb
  · linarith
  · simp only [gneg, Int.cast_neg, neg_mul, ← neg_add, abs_neg] at hb
    linarith

private lemma pq_lower (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (h5 : ¬ (5 ∣ c.1 ∧ 5 ∣ c.2)) : diskPQ c ≤ diskMax c + 5 := by
  have hb := disk_base c hc (by omega)
  have hr := abs_nonneg (c.1 : ℝ)
  have hs := abs_nonneg (c.2 : ℝ)
  unfold diskPQ
  dsimp only
  split
  · rename_i h
    have hu := pq_direct c (-1,2) hc hN (.inl rfl) (by
      rw [← angular_divides_iff _ _ (by decide)]
      norm_num [angularDivides, angularFold, gmul, gconj, gnorm]
      omega)
    rw [show angularVector (-1,2) = (-4,-2) by decide] at hu
    norm_num at hu
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
    exact max_le (by linarith [(abs_le.mp hu).1]) (by linarith)
  · rename_i h
    have hn (w : GInt) (hw : w = (-1,-2) ∨ w = (-2,1)) : ¬ GDiv w (angularFold c) := by
      have hh : ¬ (5 ∣ |c.1| ∧ 5 ∣ |c.2|) := by simpa [dvd_abs] using h5
      rcases hw with rfl | rfl <;> rw [← angular_divides_iff _ _ (by decide)] <;>
        norm_num [angularDivides, angularFold, gmul, gconj, gnorm] <;> omega
    have hu := pq_direct c (-1,-2) hc hN (.inr (.inl rfl)) (hn _ (.inl rfl))
    have hv := pq_direct c (-2,1) hc hN (.inr (.inr rfl)) (hn _ (.inr rfl))
    rw [show angularVector (-1,-2) = (4,-2) by decide] at hu
    rw [show angularVector (-2,1) = (-3,-1) by decide] at hv
    norm_num at hu hv
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
    exact max_le (max_le (abs_le.mpr (by constructor <;> linarith [abs_le.mp hu]))
      (by linarith [abs_le.mp hv])) (by linarith)


-- Except for the two principal rows of norm five it suffices to
-- compare the absolute coefficients on the rays (1,0) and (4,3).
private def pqTest (n d : GInt) : Prop :=
  let v := angularSplitLine n d
  v = ⟨4,-2,20⟩ ∨
    (v = ⟨-4,-2,20⟩ ∧ angularDivides (1,-2) n ≠ angularDivides (1,-2) d) ∨
    (20*|v.a| ≤ 3*v.den ∧ 20*(4*|v.a|+3*|v.b|) ≤ 15*v.den)

private instance (n d : GInt) : Decidable (pqTest n d) := by
  unfold pqTest; dsimp only; infer_instance

private lemma pq_test (n d : GInt) (hp : 5 ≤ gnorm n * gnorm d)
    (hu : gnorm n * gnorm d < 16) : pqTest n d := by
  let z (x y : Fin 7) : GInt := ((x : ℤ)-3, (y : ℤ)-3)
  have ht : ∀ i j k l : Fin 7, 5 ≤ gnorm (z i j) * gnorm (z k l) →
      gnorm (z i j) * gnorm (z k l) < 16 → pqTest (z i j) (z k l) := by decide +kernel
  have hex (v : GInt) (hv : gnorm v < 16) : ∃ i j, v = z i j := by
    have hx : -3 ≤ v.1 ∧ v.1 ≤ 3 := by unfold gnorm at hv; constructor <;> nlinarith
    have hy : -3 ≤ v.2 ∧ v.2 ≤ 3 := by unfold gnorm at hv; constructor <;> nlinarith
    let i : Fin 7 := ⟨(v.1+3).toNat, by omega⟩
    let j : Fin 7 := ⟨(v.2+3).toNat, by omega⟩
    exact ⟨i, j, by ext <;> simp only [z, i, j] <;> omega⟩
  have hn : 1 ≤ gnorm n := by
    have := gnorm_nonneg n
    by_contra h; rw [show gnorm n = 0 by omega, zero_mul] at hp; omega
  have hd : 1 ≤ gnorm d := by
    have := gnorm_nonneg d
    by_contra h; rw [show gnorm d = 0 by omega, mul_zero] at hp; omega
  obtain ⟨i,j,rfl⟩ := hex n (by nlinarith)
  obtain ⟨k,l,rfl⟩ := hex d (by nlinarith)
  exact ht i j k l hp hu

private lemma pq_linear (v : AngularLine) (hv : 0 < v.den)
    (ha : 20*|v.a| ≤ 3*v.den) (hb : 20*(4*|v.a|+3*|v.b|) ≤ 15*v.den)
    (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 3*x+y ≤ 20*t) (hw : 5*y ≤ 20*t) :
    |v.eval x y| ≤ t := by
  have hd : (0 : ℝ) < v.den := by exact_mod_cast hv
  have h1 : 20*|(v.a : ℝ)| ≤ 3*v.den := by exact_mod_cast ha
  have h2 : 20*(4*|(v.a : ℝ)|+3*|(v.b : ℝ)|) ≤ 15*v.den := by exact_mod_cast hb
  unfold AngularLine.eval
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
  linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hw),
    mul_nonneg (sub_nonneg.mpr h2) hy,
    mul_nonneg (abs_nonneg (v.a : ℝ)) (sub_nonneg.mpr hu)]

private lemma pq_short (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hp : 5 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hu : gnorm P.c * gnorm (P.inv * M).c < 16) :
    |(KPlusMat M : ℝ)| ≤ diskPQ M.c + 100 := by
  have h37 : Real.sqrt 37 ≤ 7 := Real.sqrt_le_iff.mpr (by norm_num)
  refine le_trans (angular_transfer M P ha hc hp (by omega) (diskPQ M.c) ?_) (by linarith)
  intro n d hprod hlo _ hd
  have he : gnorm n * gnorm d < 16 := by rw [hprod]; exact hu
  obtain ⟨h1,h2,h3,h4⟩ := pq_basic M.c
  rcases pq_test n d hlo he with h | ⟨h,hh⟩ | ⟨ha',hb'⟩
  · rw [h]
    simp only [AngularLine.eval, Int.cast_ofNat, Int.cast_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ)<20)]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<20)]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h3])
  · have hne : ¬ GDiv (1,-2) (angularFold M.c) := fun h => hh (hd _ (by decide) h)
    rw [← angular_divides_iff _ _ (by decide)] at hne
    norm_num [angularDivides, angularFold, gnorm, gmul, gconj] at hne
    have hk := h4 (by omega)
    rw [h]
    simp only [AngularLine.eval, Int.cast_ofNat, Int.cast_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ)<20)]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<20)]
    exact abs_le.mpr (by constructor <;> linarith [abs_nonneg (M.c.1 : ℝ), abs_nonneg (M.c.2 : ℝ)])
  · apply pq_linear _ _ ha' hb' _ _ _ (abs_nonneg _) (abs_nonneg _) h1 h2
    change 0 < 4*(gnorm n * gnorm d)
    omega


-- When the product is at least sixteen, the translation term is at
-- most C/8. The sum of the two remaining lengths is at most √(3C).
private lemma pq_large (M P : SL2Zi) (ha : IsPrimary M.a) (hc : IsPrimary M.c)
    (hn : P.c ≠ (0,0)) (hd : (P.inv * M).c ≠ (0,0))
    (hp : 16 ≤ gnorm P.c * gnorm (P.inv * M).c)
    (hs : (gnorm P.c + gnorm (P.inv * M).c)^2 ≤ 2 * gnorm M.c) :
    |(KPlusMat M : ℝ)| ≤ diskPQ M.c + 100 := by
  let C := Real.sqrt (gnorm M.c : ℝ)
  let Q := P.inv * M
  let x := Real.sqrt (gnorm P.c : ℝ)
  let y := Real.sqrt (gnorm Q.c : ℝ)
  have hc0 : 0 ≤ C := Real.sqrt_nonneg _
  have hx : x^2 = (gnorm P.c : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast gnorm_nonneg _)
  have hy : y^2 = (gnorm Q.c : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast gnorm_nonneg _)
  have hxy : (x^2 + y^2)^2 ≤ 2*C^2 := by
    unfold C
    rw [hx,hy,Real.sq_sqrt (by exact_mod_cast gnorm_nonneg M.c)]
    exact_mod_cast hs
  have hh : x^2+y^2 ≤ 3/2*C :=
    le_of_sq_le_sq (by nlinarith only [hxy,sq_nonneg C]) (by positivity)
  have hsum : x+y ≤ C/30+45/2 := by
    nlinarith only [hh,sq_nonneg (x-y),sq_nonneg (x+y-45)]
  have ht : 4 ≤ Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c) := by
    have hu : (16 : ℝ) ≤ (gnorm P.c : ℝ)*gnorm Q.c := by exact_mod_cast hp
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hterm : C / (2 * Real.sqrt ((gnorm P.c : ℝ) * gnorm Q.c)) ≤ C/8 :=
    div_le_div_of_nonneg_left hc0 (by norm_num) (by linarith)
  have hf : |FReal SL2Mod8.one P| ≤ 3/4*x := FReal_three_quarters _ _ hn
  have hg : |FReal (mod8 P) Q| ≤ 3/4*y := FReal_three_quarters _ _ hd
  have hrad : 3*C ≤ 20 * diskPQ M.c := pq_radius _
  apply (KPlus_splitting_bound M P ha hc hn hd).trans
  linarith only [hf,hg,hsum,hrad,hterm]

private lemma pq_upper (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c) :
    diskMax c ≤ diskPQ c + 100 := by
  apply (disk_le_iff c hc (by omega) _).mpr
  rintro M ha rfl hnot
  have hpos : M.c ≠ (0,0) := (gnorm_pos_iff _).mp (by omega)
  obtain ⟨P,hnz,hshort⟩ := exists_short_gaussian_vector M.a M.c hpos
  obtain ⟨hn,hq⟩ := short_vector_both_nonzero M P (by omega) hnz hshort
  have hQ : (P.inv * M).c = gsub (gmul P.a M.c) (gmul P.c M.a) := by
    ext <;> (simp only [SL2Zi.mul_def, SL2Zi.mul, SL2Zi.inv, gadd, gsub, gmul, gneg]; ring)
  rw [← hQ] at hq hshort
  by_cases hp : gnorm P.c * gnorm (P.inv * M).c < 5
  · have hb : 20 * |(KPlusMat M : ℝ)| ≤ max 20 (dirBase M.c : ℝ) := by
      exact_mod_cast (dir_small M P ha hc (by omega) hnot hn hq (by omega)).1
    have h := (pq_basic M.c).2.1
    have he : (dirBase M.c : ℝ) ≤ 5*|(M.c.2 : ℝ)| + 10 := by
      unfold dirBase eps4
      split <;> push_cast <;> linarith
    rcases le_total 20 (dirBase M.c : ℝ) with h' | h'
    · rw [max_eq_right h'] at hb; linarith
    · rw [max_eq_left h'] at hb; linarith [abs_nonneg (M.c.2 : ℝ)]
  by_cases hu : gnorm P.c * gnorm (P.inv * M).c < 16
  · exact pq_short M P ha hc (by omega) hu
  · exact pq_large M P ha hc hn hq (by omega) hshort

/-- Uniform error for the two angular envelopes away from multiples of five. -/
theorem disk_pq_error (c : GInt) (hc : IsPrimary c) (hN : 196 < gnorm c)
    (h5 : ¬ (5 ∣ c.1 ∧ 5 ∣ c.2)) : |diskMax c - diskPQ c| ≤ 100 := by
  exact abs_le.mpr ⟨by linarith [pq_lower c hc hN h5], by linarith [pq_upper c hc hN]⟩

end Paper20
