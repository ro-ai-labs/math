import Paper20.AngularTableProfiles
import Paper20.DiskValue

/-! The finite angular mixture. The two Boolean indices stand for P (true)
and Q (false). The other indices specify the seven divisibility tests. -/
namespace Paper20
open Paper7 Real MeasureTheory

def diskIndex (c : GInt) : Fin 128 ⊕ Bool :=
  if (c.1-2*c.2)%5 ≠ 0 then .inr true else if c.2%5 ≠ 0 then .inr false
  else .inl (angularMask c)

def diskRows (i : Fin 128 ⊕ Bool) : List AngularLine :=
  match i with
  | .inl m => angularRows m
  | .inr true => [⟨4,2,20⟩,⟨0,1,4⟩]
  | .inr false => [⟨4,-2,20⟩,⟨3,1,20⟩,⟨0,1,4⟩]

noncomputable def diskLines (i : Fin 128 ⊕ Bool) : Finset (ℝ × ℝ) := by
  classical
  exact ((diskRows i).map (fun l => ((l.a:ℝ)/l.den,(l.b:ℝ)/l.den))).toFinset

noncomputable def diskAngle (z : GInt) : ℝ := arctan ((z.2:ℝ) / z.1)

noncomputable def diskModel (c : GInt) : ℝ :=
  diskValue (diskLines (diskIndex c)) (diskAngle c)

noncomputable def diskMix (f : Fin 128 ⊕ Bool → ℝ) : ℝ :=
  (20*f (.inr true) + 4*f (.inr false) +
    (∑ m : Fin 128, (angularMass m : ℝ)*f (.inl m))/601769961)/25

noncomputable def diskCDF (z : ℝ) : ℝ :=
  2/π * diskMix (fun i => diskArea (diskLines i) z)

theorem disk_mix_const (t : ℝ) : diskMix (fun _ => t) = t := by
  unfold diskMix
  rw [← Finset.sum_mul, ← Nat.cast_sum, angular_mass_total]
  ring

theorem disk_mix_mono (f g : Fin 128 ⊕ Bool → ℝ) (h : ∀ i, f i ≤ g i) :
    diskMix f ≤ diskMix g := by
  have hh : (∑ m : Fin 128, (angularMass m : ℝ)*f (.inl m)) ≤
      ∑ m : Fin 128, (angularMass m : ℝ)*g (.inl m) :=
    Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (h _) (by positivity))
  unfold diskMix
  linarith only [hh,h (.inr true),h (.inr false)]

theorem disk_value_eq (i : Fin 128 ⊕ Bool) (θ : ℝ) :
    diskValue (diskLines i) θ =
      (diskRows i).foldr (fun l t => max |l.eval (cos θ) (sin θ)| t) 0 := by
  classical
  apply eq_of_forall_ge_iff
  intro t
  unfold diskValue diskLines
  rw [Finset.sup'_le_iff]
  generalize diskRows i = L
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.foldr_cons,max_le_iff,← ih]
    simp only [List.map_cons,List.toFinset_cons]
    rw [Finset.insert_comm]
    simp only [Finset.forall_mem_insert]
    simp only [AngularLine.eval, add_div, div_mul_eq_mul_div]

theorem disk_value_profile (m : Fin 128) (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    diskValue (diskLines (.inl m)) θ =
      angularProfileValue (angularProfileIndex m) (cos θ) (sin θ) := by
  rw [disk_value_eq]
  exact angular_profile_eq _ _ _ (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,pi_pos], hθ.2⟩)
    (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,pi_pos]))

private lemma value_le_iff (i : Fin 128 ⊕ Bool) (θ z : ℝ) :
    diskValue (diskLines i) θ ≤ z ↔ 0 ≤ z ∧
      ∀ l ∈ diskRows i, |l.eval (cos θ) (sin θ)| ≤ z := by
  rw [disk_value_eq]
  generalize diskRows i = L
  induction L with
  | nil => simp
  | cons l L ih => simp only [List.foldr_cons, max_le_iff, ih, List.forall_mem_cons]; tauto

private lemma vertical (i : Fin 128 ⊕ Bool) (θ : ℝ) :
    sin θ/4 ≤ diskValue (diskLines i) θ := by
  have hb : (⟨0,1,4⟩ : AngularLine) ∈ diskRows i := by
    rcases i with m | (_|_) <;> simp [diskRows,angularRows]
  have h := ((value_le_iff i θ _).mp le_rfl).2 _ hb
  norm_num [AngularLine.eval] at h
  exact (le_abs_self _).trans h

theorem disk_floor (i : Fin 128 ⊕ Bool) (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    2/25 ≤ diskValue (diskLines i) θ := by
  have hx := cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [hθ.1,pi_pos], hθ.2⟩)
  have hy := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,pi_pos])
  have hb := vertical i θ
  by_contra! h
  have hs : sin θ < 8/25 := by linarith
  have ha : (4*cos θ+3*sin θ)/50 ≤ diskValue (diskLines i) θ := by
    have hh := ((value_le_iff i θ _).mp le_rfl).2
    rcases i with m | (_|_)
    · have h' := hh ⟨4,3,50⟩ (by simp [diskRows,angularRows])
      norm_num [AngularLine.eval] at h'
      exact (le_abs_self _).trans h'
    · have h' := hh ⟨3,1,20⟩ (by decide)
      norm_num [AngularLine.eval] at h'
      have : 9/10 ≤ cos θ := by nlinarith [sin_sq_add_cos_sq θ]
      linarith [(le_abs_self _).trans h']
    · have h' := hh ⟨4,2,20⟩ (by decide)
      norm_num [AngularLine.eval] at h'
      linarith [(le_abs_self _).trans h']
  have hu : 4*cos θ+3*sin θ < 4 := by linarith
  have he : 9/10 ≤ cos θ := by nlinarith [sin_sq_add_cos_sq θ]
  nlinarith [sin_sq_add_cos_sq θ, mul_nonneg (sub_nonneg.mpr he) hy]

private lemma short_line (i : Fin 128 ⊕ Bool) (l : AngularLine) (hl : l ∈ diskRows i)
    (h : l ≠ ⟨0,1,4⟩) : 0 < l.den ∧ 20*(l.a^2+l.b^2) ≤ l.den^2 := by
  rcases i with m | (_|_)
  · simp only [diskRows,angularRows,List.mem_cons,List.mem_map] at hl
    rcases hl with rfl|rfl|⟨w,hw,rfl⟩
    · decide
    · contradiction
    have hw' := (List.mem_filter.mp hw).1
    simp only [angularDirect,List.mem_cons,List.not_mem_nil,or_false] at hw'
    rcases hw' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · simp [diskRows] at hl
    rcases hl with rfl|rfl|rfl <;> first | contradiction | decide
  · simp [diskRows] at hl
    rcases hl with rfl|rfl <;> first | contradiction | decide

theorem disk_tail_iff (i : Fin 128 ⊕ Bool) (θ z : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) (π/2))
    (hz : 1/(2*√5) ≤ z) : diskValue (diskLines i) θ ≤ z ↔ sin θ ≤ 4*z := by
  have hy := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,pi_pos])
  constructor
  · intro h; linarith [vertical i θ]
  intro hs
  have hz' : 0 ≤ z := le_trans (by positivity) hz
  refine (value_le_iff _ _ _).mpr ⟨hz',?_⟩
  intro l hl
  by_cases h : l = ⟨0,1,4⟩
  · subst l; norm_num [AngularLine.eval]; rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨hd,hb⟩ := short_line i l hl h
  have hh : 20*((l.a:ℝ)^2+(l.b:ℝ)^2) ≤ (l.den:ℝ)^2 := by exact_mod_cast hb
  have hp : (0:ℝ) < l.den := by exact_mod_cast hd
  apply le_trans _ hz
  rw [AngularLine.eval, abs_div, abs_of_pos hp, div_le_div_iff₀ hp (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have he := congrArg (fun x => ((l.a:ℝ)^2+(l.b:ℝ)^2)*x) (sin_sq_add_cos_sq θ)
  nlinarith only [hh,he,sq_nonneg ((l.a:ℝ)*sin θ - l.b*cos θ)]

end Paper20
