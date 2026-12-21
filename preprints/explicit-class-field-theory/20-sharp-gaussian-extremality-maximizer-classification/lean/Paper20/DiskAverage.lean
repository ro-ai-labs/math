import Paper20.DiskProfiles
import Paper20.DiskSample
import Paper20.DiskFold
import Paper20.DiskSectorEnvelope

/-! Transfer from a single residue class to primary moduli.
All error constants are independent of the sublevel parameter. -/
namespace Paper20
open Paper7 Real

theorem disk_index_period (c : GInt) :
    diskIndex (c.1 % diskPeriod,c.2 % diskPeriod) = diskIndex c := by
  have hd : (5:ℤ) ∣ diskPeriod := by decide
  have h : (c.1 % diskPeriod - 2 * (c.2 % diskPeriod)) % 5 = (c.1-2*c.2)%5 := by
    rw [Int.sub_emod, Int.mul_emod, Int.emod_emod_of_dvd _ hd, Int.emod_emod_of_dvd _ hd,
      ← Int.mul_emod, ← Int.sub_emod]
  simp only [diskIndex,h,disk_mask_period,Int.emod_emod_of_dvd _ hd]

private lemma weighted (f : Fin 128 ⊕ Bool → ℝ) (R : ℝ) :
    2 * (∑ a : Fin diskPeriod, ∑ b : Fin diskPeriod,
      if (a.val:ℤ)%2 = 1 ∧ (b.val:ℤ)%2 = 0 then
        R^2 * f (diskIndex (a.val,b.val)) / (2*(diskPeriod:ℝ)^2) else 0) =
      R^2/4 * diskMix f := by
  have h := disk_crt_average (f (.inr true)) (f (.inr false)) (fun m => f (.inl m))
  have h' : (∑ a : Fin diskPeriod, ∑ b : Fin diskPeriod,
      if (a.val:ℤ)%2 = 1 ∧ (b.val:ℤ)%2 = 0 then f (diskIndex (a.val,b.val)) else 0) =
      (diskPeriod:ℝ)^2/100*(25*diskMix f) := by
    unfold diskMix
    rw [mul_div_cancel₀ _ (by norm_num : (25:ℝ) ≠ 0)]
    convert h using 3
    simp only [diskIndex,apply_ite f]
  have hp : (0:ℝ) < diskPeriod := by exact_mod_cast (show 0 < diskPeriod by decide)
  calc
    _ = 2 * (R^2 * (∑ a : Fin diskPeriod, ∑ b : Fin diskPeriod,
        if (a.val:ℤ)%2 = 1 ∧ (b.val:ℤ)%2 = 0 then f (diskIndex (a.val,b.val)) else 0) /
        (2*(diskPeriod:ℝ)^2)) := by
          simp only [Finset.mul_sum,Finset.sum_div,mul_ite,mul_zero,ite_div,zero_div]
    _ = _ := by rw [h']; field_simp; ring

private lemma total_pos {ι : Type} [Fintype ι] (k : ι → ι → ℝ) (hk : ∀ a b, 0 < k a b) :
    0 < 100 + 2 * ∑ a, ∑ b, k a b := by
  have hn : (0:ℝ) ≤ ∑ a, ∑ b, k a b := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => (hk a b).le
  linarith

private lemma average (p : ℝ → (Fin 128 ⊕ Bool) → ℝ → Prop)
    (f : ℝ → (Fin 128 ⊕ Bool) → ℝ)
    (h : ∀ (i : Fin 128 ⊕ Bool) (a b : Fin diskPeriod), ∃ K : ℝ, 0 < K ∧
      ∀ R z : ℝ, 1 ≤ R →
        |(Set.ncard {c : GInt | 0 < c.1 ∧ 0 < c.2 ∧ (gnorm c:ℝ) ≤ R^2 ∧
          c.1 % diskPeriod = a.val ∧ c.2 % diskPeriod = b.val ∧ p z i (diskAngle c)} : ℝ) -
          R^2 * f z i / (2*(diskPeriod:ℝ)^2)| ≤ K*(R+1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |(Set.ncard {c ∈ diskSample R |
        p z (diskIndex (angularFold c)) (diskAngle (angularFold c))} : ℝ) -
        R^2/4 * diskMix (f z)| ≤ K*(R+1) := by
  classical
  have hw := weighted
  have hF := disk_fold_count
  have hI := disk_index_period
  generalize diskPeriod = q at hw hF hI h
  choose K hk hh using fun (a b : Fin q) => h (diskIndex (a.val,b.val)) a b
  refine ⟨_, total_pos K hk, ?_⟩
  intro R z hr
  have h1 := hF R hr (fun c => p z (diskIndex c) (diskAngle c))
  simp only [diskSample,Set.mem_ofPred_eq,and_assoc]
  rw [← hw]
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 ?_).trans (show
    100*(R+1)+2*((∑ a, ∑ b, K a b)*(R+1)) ≤ _ by rw [add_mul,mul_assoc]))
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  split
  · have eq : {c : GInt | 0 < c.1 ∧ 0 < c.2 ∧ (gnorm c:ℝ) ≤ R^2 ∧
          c.1 % q = a.val ∧ c.2 % q = b.val ∧ p z (diskIndex c) (diskAngle c)} =
        {c : GInt | 0 < c.1 ∧ 0 < c.2 ∧ (gnorm c:ℝ) ≤ R^2 ∧
          c.1 % q = a.val ∧ c.2 % q = b.val ∧
          p z (diskIndex (a.val,b.val)) (diskAngle c)} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      by_cases ha : c.1 % q = a.val
      · by_cases hb : c.2 % q = b.val
        · rw [← ha,← hb,hI]
        · simp [hb]
      · simp [ha]
    rw [eq]
    exact hh a b R z hr
  · rw [sub_self,abs_zero]
    exact mul_nonneg (hk a b).le (by linarith)

theorem disk_model_count :
    ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |(Set.ncard {c ∈ diskSample R | diskModel (angularFold c) ≤ z} : ℝ) -
        π*R^2/8 * diskCDF z| ≤ K*(R+1) := by
  have hp : (0:ℤ) < diskPeriod := by decide
  obtain ⟨K,hK,h⟩ := average (fun z i θ => diskValue (diskLines i) θ ≤ z)
    (fun z i => diskArea (diskLines i) z)
    (fun i a b => disk_envelope (diskLines i) _ _ _ hp (by positivity)
      (by exact_mod_cast a.isLt) (by positivity) (by exact_mod_cast b.isLt))
  refine ⟨K,hK,fun R z hR => ?_⟩
  rw [diskCDF,show ∀ t : ℝ, π*R^2/8*(2/π*t) = R^2/4*t by intro t; field_simp; ring]
  exact h R z hR

/-- The area estimate with an arbitrary subset of arithmetic types. -/
theorem disk_sector_count (p : Fin 128 ⊕ Bool → Prop) [DecidablePred p] :
    ∃ K : ℝ, 0<K ∧ ∀ R θ : ℝ, 1 ≤ R → 0 ≤ θ → θ ≤ π/2 →
      |(Set.ncard {c ∈ diskSample R |
        p (diskIndex (angularFold c)) ∧ diskAngle (angularFold c) ≤ θ} : ℝ) -
        R^2/4 * diskMix (fun i => if p i then θ else 0)| ≤ K*(R+1) := by
  let cut (t : ℝ) := min (π/2) (max 0 t)
  have hc : ∀ t, 0 ≤ cut t := fun t => le_min (by positivity) (le_max_left _ _)
  have hp : (0:ℤ) < diskPeriod := by decide
  suffices ∃ K : ℝ, 0<K ∧ ∀ R θ : ℝ, 1 ≤ R →
      |(Set.ncard {c ∈ diskSample R |
        p (diskIndex (angularFold c)) ∧ diskAngle (angularFold c) ≤ cut θ} : ℝ) -
        R^2/4 * diskMix (fun i => if p i then cut θ else 0)| ≤ K*(R+1) by
    obtain ⟨K,hK,h⟩ := this
    refine ⟨K,hK,fun R θ hR hθ ht => ?_⟩
    simpa only [cut,max_eq_right hθ,min_eq_right ht] using h R θ hR
  apply average (fun z i θ => p i ∧ θ ≤ cut z) (fun z i => if p i then cut z else 0)
  intro i a b
  refine ⟨10,by norm_num,?_⟩
  intro R z hr
  by_cases hi : p i
  · simp only [hi,true_and,ite_true]
    exact disk_sector R (cut z) _ _ _ hr hp (by positivity)
      (by exact_mod_cast a.isLt) (by positivity) (by exact_mod_cast b.isLt)
      (hc z) (min_le_left _ _)
  · simp [hi]
    linarith

theorem disk_denominator :
    ∃ K : ℝ, 0<K ∧ ∀ R : ℝ, 1 ≤ R →
      |((diskSample R).ncard:ℝ) - π*R^2/8| ≤ K*(R+1) := by
  obtain ⟨K,hK,h⟩ := disk_sector_count (fun _ => True)
  refine ⟨K,hK,fun R hR => ?_⟩
  have hh := h R (π/2) hR (by positivity) le_rfl
  have ht (c : GInt) : diskAngle c ≤ π/2 := (arctan_lt_pi_div_two _).le
  simpa only [ht,true_and,Set.sep_true,ite_true,disk_mix_const,
    show R^2/4*(π/2) = π*R^2/8 by ring] using hh

end Paper20
