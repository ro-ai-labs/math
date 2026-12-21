import Paper20.DiskPointwise
import Paper20.DiskAverage
import Paper20.DiskSupport

/-! A dyadic comparison. On a shell the test can change only in an
angular band of width O(1/R) in value, hence O(1/√R) in measure. -/
namespace Paper20
open Paper7 Real Set

private def modelSet (R z : ℝ) : Set GInt :=
  {c ∈ diskSample R | diskModel (angularFold c) ≤ z}

private def actualSet (R z : ℝ) : Set GInt :=
  {c ∈ diskSample R | diskMax c / √(gnorm c:ℝ) ≤ z}

private def changed (R z : ℝ) : Set GInt :=
  {c ∈ diskSample R | ¬ (diskMax c / √(gnorm c:ℝ) ≤ z ↔ diskModel (angularFold c) ≤ z)}

private lemma finite_sample (R : ℝ) : (diskSample R).Finite :=
  (disk_finite R).subset fun _ h => h.2.2

private lemma finite_model (R z : ℝ) : (modelSet R z).Finite :=
  (finite_sample R).subset fun _ h => h.1

private lemma finite_changed (R z : ℝ) : (changed R z).Finite :=
  (finite_sample R).subset fun _ h => h.1

private lemma compare_count (R z : ℝ) :
    |((actualSet R z).ncard:ℝ) - (modelSet R z).ncard| ≤ (changed R z).ncard := by
  have ha : (actualSet R z).Finite := (finite_sample R).subset fun _ h => h.1
  have h1 : actualSet R z ⊆ modelSet R z ∪ changed R z := by
    rintro c ⟨hc,he⟩
    by_cases h : diskModel (angularFold c) ≤ z
    · exact .inl ⟨hc,h⟩
    · exact .inr ⟨hc,fun hu => h (hu.mp he)⟩
  have h2 : modelSet R z ⊆ actualSet R z ∪ changed R z := by
    rintro c ⟨hc,he⟩
    by_cases h : diskMax c / √(gnorm c:ℝ) ≤ z
    · exact .inl ⟨hc,h⟩
    · exact .inr ⟨hc,fun hu => h (hu.mpr he)⟩
  apply abs_sub_le_iff.mpr
  rw [sub_le_iff_le_add,sub_le_iff_le_add,add_comm,add_comm _ ((actualSet R z).ncard:ℝ)]
  constructor
  · exact_mod_cast (ncard_le_ncard h1 ((finite_model R z).union (finite_changed R z))).trans
      (ncard_union_le _ _)
  · exact_mod_cast (ncard_le_ncard h2 (ha.union (finite_changed R z))).trans (ncard_union_le _ _)

private lemma shell (R z : ℝ) (hr : 32 ≤ R) :
    (changed R z).ncard ≤ (changed (R/2) z).ncard +
      (modelSet R (z+200/R) \ modelSet R (z-200/R)).ncard := by
  have hs : changed R z ⊆ changed (R/2) z ∪
      (modelSet R (z+200/R) \ modelSet R (z-200/R)) := by
    rintro c ⟨hc,h⟩
    by_cases h' : (gnorm c:ℝ) ≤ (R/2)^2
    · exact .inl ⟨⟨hc.1,hc.2.1,h'⟩,h⟩
    have hn : 196 < gnorm c := by exact_mod_cast (show (196:ℝ) < gnorm c by nlinarith)
    have hv : R/2 < √(gnorm c:ℝ) := (Real.lt_sqrt (by linarith)).mpr (lt_of_not_ge h')
    have he := disk_pointwise c hc.1 hn
    have hd : 100 / √(gnorm c:ℝ) ≤ 200 / R := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hu := abs_le.mp (he.trans hd)
    have hp : 0 < 200/R := div_pos (by norm_num) (by linarith)
    right
    refine ⟨⟨hc,?_⟩,?_⟩
    · by_contra! hbig
      exact h (iff_of_false (by linarith) (by linarith))
    · rintro ⟨_,hl⟩
      exact h (iff_of_true (by linarith) (by linarith))
  exact (ncard_le_ncard hs ((finite_changed _ _).union ((finite_model _ _).sdiff))).trans
    (ncard_union_le _ _)

private lemma band (A B : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hA : ∀ R z : ℝ, 1 ≤ R → |((modelSet R z).ncard:ℝ) - π*R^2/8*diskCDF z| ≤ A*(R+1))
    (hB : ∀ x y : ℝ, x ≤ y → |diskCDF y - diskCDF x| ≤ B*√(y-x))
    (R z : ℝ) (hr : 1 ≤ R) :
    ((modelSet R (z+200/R) \ modelSet R (z-200/R)).ncard : ℝ) ≤
      (4*A+3*π*B)*(R*√R) := by
  have hp : 0 < R := by linarith
  have ht : z-200/R ≤ z+200/R := by linarith [show 0 < 200/R by positivity]
  have hs : modelSet R (z-200/R) ⊆ modelSet R (z+200/R) :=
    fun _ h => ⟨h.1,h.2.trans ht⟩
  have hd := congrArg (Nat.cast : ℕ → ℝ)
    (ncard_sdiff_add_ncard_of_subset hs (finite_model _ _))
  rw [Nat.cast_add] at hd
  have h := (le_abs_self _).trans (hB _ _ ht)
  rw [show z+200/R-(z-200/R) = 400/R by ring,Real.sqrt_div (by norm_num),
    show √400 = 20 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at h
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ π*R^2/8 by positivity)
  have he : π*R^2/8*(B*(20/√R)) = (5/2)*π*B*(R*√R) := by
    field_simp
    rw [sq_sqrt hp.le]
    ring
  rw [he] at h1
  have hr' : 1 ≤ √R := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have h2 : 2*A*(R+1) ≤ 4*A*(R*√R) := by
    nlinarith only [mul_le_mul_of_nonneg_left (show R+1 ≤ 2*(R*√R) by nlinarith) ha.le]
  linarith only [hd,h1,h2,(abs_le.mp (hA _ (z+200/R) hr)).2,
    (abs_le.mp (hA _ (z-200/R) hr)).1,show 0 ≤ π*B*(R*√R) by positivity]

private lemma dyadic (C : ℝ) (hc : 0 < C)
    (h : ∀ R z : ℝ, 32 ≤ R →
      ((changed R z).ncard:ℝ) ≤ (changed (R/2) z).ncard + C*(R*√R)) :
    ∃ K : ℝ, 0<K ∧ ∀ R z : ℝ, 1 ≤ R → ((changed R z).ncard:ℝ) ≤ K*(R*√R) := by
  let K := 2*C+((diskSample 32).ncard:ℝ)
  have hk : 0 < K := by unfold K; positivity
  have aux (n : ℕ) (R z : ℝ) (hr : 1 ≤ R) (hu : R ≤ n) :
      ((changed R z).ncard:ℝ) ≤ K*(R*√R) := by
    induction n generalizing R with
    | zero => norm_num at hu; linarith
    | succ n ih =>
      push_cast at hu
      by_cases hl : R ≤ 32
      · have sub : changed R z ⊆ diskSample 32 := by
          rintro c ⟨⟨hp,hn,hs⟩,_⟩
          exact ⟨hp,hn,by nlinarith⟩
        have hn : ((changed R z).ncard:ℝ) ≤ (diskSample 32).ncard :=
          by exact_mod_cast ncard_le_ncard sub (finite_sample 32)
        have h1 : 1 ≤ √R := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
        exact hn.trans ((show ((diskSample 32).ncard:ℝ) ≤ K by unfold K; linarith).trans
          (le_mul_of_one_le_right hk.le (one_le_mul_of_one_le_of_one_le hr h1)))
      have ih' := ih (R/2) (by linarith) (by linarith)
      have hs : K*(R/2*√(R/2)) ≤ K*(R/2*√R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
          (by linarith)) hk.le
      have hh : 2*C ≤ K := le_add_of_nonneg_right (by positivity)
      linarith only [h R z (by linarith),ih',hs,mul_le_mul_of_nonneg_right hh
        (show 0 ≤ R*√R by positivity)]
  exact ⟨K,hk,fun R z hR => aux ⌈R⌉₊ R z hR (Nat.le_ceil _)⟩

/-- Uniform count estimate for the actual symbol, before dividing by the
size of the primary sample. -/
theorem disk_actual_count :
    ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |({c ∈ diskSample R | diskMax c / √(gnorm c:ℝ) ≤ z}.ncard:ℝ)
        - π*R^2/8*diskCDF z| ≤ K*(R*√R) := by
  obtain ⟨A,ha,hA⟩ := disk_model_count
  obtain ⟨B,hb,hB⟩ := disk_cdf_holder
  obtain ⟨K,hK,hh⟩ := dyadic (4*A+3*π*B) (by positivity) (by
    intro R z hr
    have hu := shell R z hr
    have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
    rw [Nat.cast_add] at hu'
    exact hu'.trans (add_le_add_right (band A B ha hb hA hB R z (by linarith)) _))
  refine ⟨K+2*A,by positivity,?_⟩
  intro R z hr
  have hs : 1 ≤ √R := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h1 : A*(R+1) ≤ 2*A*(R*√R) := by
    nlinarith only [mul_le_mul_of_nonneg_left (show R+1 ≤ 2*(R*√R) by nlinarith) ha.le]
  exact (abs_sub_le _ _ _).trans ((add_le_add ((compare_count R z).trans (hh R z hr))
    ((hA R z hr).trans h1)).trans (by rw [add_mul]))

end Paper20
