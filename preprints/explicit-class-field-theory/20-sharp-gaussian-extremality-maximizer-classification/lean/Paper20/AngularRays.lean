import Paper20.AngularTableProfiles

/-! Exact identification of an angular profile from two of its values.
Both sample slopes are in the first quadrant and are given in increasing order. -/
namespace Paper20
open Paper7

private def late (j : Fin 12) : AngularLine :=
  let p := angularProfile j
  if p.left.1 ≤ 2*p.left.2 then p.first
  else if p.right.1 ≤ 2*p.right.2 then p.middle
  else angularLast

private lemma first_eval (j : Fin 12) {t : ℝ} (ht : t ≤ 1/68) :
    angularProfileValue j 1 t = (angularProfile j).first.eval 1 t := by
  let z := (angularProfile j).left
  have hh : 0 < z.1 ∧ z.1 ≤ 68*z.2 := by unfold z; revert j; decide
  have ha : (0:ℝ) < z.1 := by exact_mod_cast hh.1
  have hb : (z.1:ℝ) ≤ 68*z.2 := by exact_mod_cast hh.2
  exact ite_eq_left (show (z.1:ℝ)*t ≤ z.2*1 by nlinarith)

private lemma late_eval (j : Fin 12) {t : ℝ} (hl : 9/19 < t) (hu : t < 1/2) :
    angularProfileValue j 1 t = (late j).eval 1 t := by
  have h (z : GInt) (hz : 0 < z.1 ∧ (19*z.2 ≤ 9*z.1 ∨ z.1 ≤ 2*z.2)) :
      (z.1:ℝ)*t ≤ z.2*1 ↔ z.1 ≤ 2*z.2 := by
    have ha : (0:ℝ) < z.1 := by exact_mod_cast hz.1
    rcases hz.2 with he | he
    · have hb : 19*(z.2:ℝ) ≤ 9*z.1 := by exact_mod_cast he
      exact iff_of_false (by nlinarith) (by omega)
    have hb : (z.1:ℝ) ≤ 2*z.2 := by exact_mod_cast he
    exact iff_of_true (by nlinarith) he
  simp only [angularProfileValue,late,h (angularProfile j).left (by revert j; decide),
    h (angularProfile j).right (by revert j; decide)]
  split_ifs <;> rfl

-- Two affine functions are strictly ordered inside an interval if their
-- endpoint differences have the same weak sign and one is nonzero.
private def separates (l k : AngularLine) (a b : GInt) : Bool :=
  let u := l.dot a * k.den - k.dot a * l.den
  let v := l.dot b * k.den - k.dot b * l.den
  decide (0 < l.den ∧ 0 < k.den ∧ 0 ≤ u*v ∧ u+v ≠ 0)

private lemma apart (l k : AngularLine) (a b : GInt) {t : ℝ}
    (ha : (a.2:ℝ) < a.1*t) (hb : (b.1:ℝ)*t < b.2)
    (hs : separates l k a b) : l.eval 1 t ≠ k.eval 1 t := by
  let d (z : GInt) := l.dot z*k.den-k.dot z*l.den
  have hh : 0 < l.den ∧ 0 < k.den ∧ 0 ≤ d a*d b ∧ d a+d b ≠ 0 :=
    of_decide_eq_true hs
  have hl : (0:ℝ) < l.den := by exact_mod_cast hh.1
  have hk : (0:ℝ) < k.den := by exact_mod_cast hh.2.1
  intro he
  rw [AngularLine.eval,AngularLine.eval,div_eq_div_iff hl.ne' hk.ne'] at he
  have hz : (d a:ℝ)*(b.2-b.1*t)+(d b:ℝ)*(a.1*t-a.2) = 0 := by
    simp only [d,AngularLine.dot,Int.cast_add,Int.cast_sub,Int.cast_mul]
    linear_combination ((a.1:ℝ)*b.2-a.2*b.1)*he
  have hp : (0:ℝ) ≤ (d a:ℝ)*d b := by exact_mod_cast hh.2.2.1
  have hn : (d a:ℝ)+d b ≠ 0 := by exact_mod_cast hh.2.2.2
  have ha' := sub_pos.mpr ha
  have hb' := sub_pos.mpr hb
  rcases lt_trichotomy (d a:ℝ) 0 with h|h|h
  · have h' : (d b:ℝ) ≤ 0 := by nlinarith
    linarith only [hz,mul_neg_of_neg_of_pos h hb',mul_nonpos_of_nonpos_of_nonneg h' ha'.le]
  · rw [h,zero_mul,zero_add] at hz
    exact hn (by rw [h,zero_add]; exact (mul_eq_zero.mp hz).resolve_right ha'.ne')
  · have h' : (0:ℝ) ≤ d b := by nlinarith
    linarith only [hz,mul_pos h hb',mul_nonneg h' ha'.le]

private lemma distinguish (s t : ℝ) (hs : 0 < s) (hu : s < 1/68)
    (ht : 9/19 < t) (hv : t < 1/2) :
    Function.Injective (fun j => (angularProfileValue j 1 s, angularProfileValue j 1 t)) := by
  have cert : ∀ i j : Fin 12, i = j ∨
      separates (angularProfile i).first (angularProfile j).first (1,0) (68,1) ∨
      separates (late i) (late j) (19,9) (2,1) := by decide +kernel
  intro i j h
  simp only [Prod.mk.injEq,first_eval _ hu.le,late_eval _ ht hv] at h
  rcases cert i j with he|he|he
  · exact he
  · exact False.elim (apart _ _ _ _ (by norm_num; linarith) (by norm_num; linarith) he h.1)
  · exact False.elim (apart _ _ _ _ (by norm_num; linarith) (by norm_num; linarith) he h.2)

private lemma row0 (t : ℝ) :
    angularProfileValue 0 1 t = (if 19*t ≤ 9 then (8+(2)*t)/68
      else if 7*t ≤ 4 then (4+6*t)/52 else t/4) := by
  change (if ((19:ℤ):ℝ)*t ≤ ((9:ℤ):ℝ)*1 then (⟨8,2,68⟩:AngularLine).eval 1 t
    else if ((7:ℤ):ℝ)*t ≤ ((4:ℤ):ℝ)*1 then (⟨4,6,52⟩:AngularLine).eval 1 t
    else (⟨0,1,4⟩:AngularLine).eval 1 t) = _
  norm_num [AngularLine.eval]

private lemma row3 (t : ℝ) :
    angularProfileValue 3 1 t = (if 15*t ≤ 8 then (8+(2)*t)/68
      else t/4) := by
  change (if ((15:ℤ):ℝ)*t ≤ ((8:ℤ):ℝ)*1 then (⟨8,2,68⟩:AngularLine).eval 1 t
    else if ((15:ℤ):ℝ)*t ≤ ((8:ℤ):ℝ)*1 then (⟨0,1,4⟩:AngularLine).eval 1 t
    else (⟨0,1,4⟩:AngularLine).eval 1 t) = _
  norm_num [AngularLine.eval]

private lemma row4 (t : ℝ) :
    angularProfileValue 4 1 t = (if 23*t ≤ 7 then (8+(-2)*t)/68
      else if 2*t ≤ 1 then (3+3*t)/36 else t/4) := by
  change (if ((23:ℤ):ℝ)*t ≤ ((7:ℤ):ℝ)*1 then (⟨8,-2,68⟩:AngularLine).eval 1 t
    else if ((2:ℤ):ℝ)*t ≤ ((1:ℤ):ℝ)*1 then (⟨3,3,36⟩:AngularLine).eval 1 t
    else (⟨0,1,4⟩:AngularLine).eval 1 t) = _
  norm_num [AngularLine.eval]

private lemma row7 (t : ℝ) :
    angularProfileValue 7 1 t = (if 19*t ≤ 8 then (8+(-2)*t)/68
      else t/4) := by
  change (if ((19:ℤ):ℝ)*t ≤ ((8:ℤ):ℝ)*1 then (⟨8,-2,68⟩:AngularLine).eval 1 t
    else if ((19:ℤ):ℝ)*t ≤ ((8:ℤ):ℝ)*1 then (⟨0,1,4⟩:AngularLine).eval 1 t
    else (⟨0,1,4⟩:AngularLine).eval 1 t) = _
  norm_num [AngularLine.eval]

private lemma row9 (t : ℝ) :
    angularProfileValue 9 1 t = (if 43*t ≤ 1 then (12+(2)*t)/148
      else if 19*t ≤ 8 then (4+3*t)/50 else t/4) := by
  change (if ((43:ℤ):ℝ)*t ≤ ((1:ℤ):ℝ)*1 then (⟨12,2,148⟩:AngularLine).eval 1 t
    else if ((19:ℤ):ℝ)*t ≤ ((8:ℤ):ℝ)*1 then (⟨4,3,50⟩:AngularLine).eval 1 t
    else (⟨0,1,4⟩:AngularLine).eval 1 t) = _
  norm_num [AngularLine.eval]

private lemma row10 (t : ℝ) :
    angularProfileValue 10 1 t = (if 68*t ≤ 1 then (12+(-2)*t)/148
      else if 19*t ≤ 8 then (4+3*t)/50 else t/4) := by
  change (if ((68:ℤ):ℝ)*t ≤ ((1:ℤ):ℝ)*1 then (⟨12,-2,148⟩:AngularLine).eval 1 t
    else if ((19:ℤ):ℝ)*t ≤ ((8:ℤ):ℝ)*1 then (⟨4,3,50⟩:AngularLine).eval 1 t
    else (⟨0,1,4⟩:AngularLine).eval 1 t) = _
  norm_num [AngularLine.eval]

private lemma row11 (t : ℝ) :
    angularProfileValue 11 1 t = (if 19*t ≤ 8 then (4+(3)*t)/50
      else t/4) := by
  change (if ((19:ℤ):ℝ)*t ≤ ((8:ℤ):ℝ)*1 then (⟨4,3,50⟩:AngularLine).eval 1 t
    else if ((19:ℤ):ℝ)*t ≤ ((8:ℤ):ℝ)*1 then (⟨0,1,4⟩:AngularLine).eval 1 t
    else (⟨0,1,4⟩:AngularLine).eval 1 t) = _
  norm_num [AngularLine.eval]

/-- Two ordered slopes identify the row precisely in this open rectangle.
Taking equal slopes shows that no single slope identifies all rows. -/
theorem angular_two_rays (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Function.Injective (fun j => (angularProfileValue j 1 s, angularProfileValue j 1 t)) ↔
      0 < s ∧ s < 1/68 ∧ 9/19 < t ∧ t < 1/2 := by
  refine ⟨?_,fun h => distinguish s t h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  intro hi
  have ne (i j : Fin 12) (hij : i ≠ j) (h : angularProfileValue i 1 s = angularProfileValue j 1 s)
      (h' : angularProfileValue i 1 t = angularProfileValue j 1 t) : False :=
    hij (hi (Prod.ext h h'))
  have e10 (u : ℝ) (hu : 1/68 ≤ u) : angularProfileValue 10 1 u = angularProfileValue 11 1 u := by
    rw [row10,row11]
    split
    · rw [ite_eq_left (by linarith)]
      linarith
    · rfl
  have hu : s < 1/68 := by
    by_contra! h
    exact ne 10 11 (by decide) (e10 s h) (e10 t (h.trans hst))
  have e0 (u : ℝ) (hu : u ≤ 9/19) : angularProfileValue 0 1 u = angularProfileValue 3 1 u := by
    rw [row0,row3,ite_eq_left (by linarith),ite_eq_left (by linarith)]
  have hl : 9/19 < t := by
    by_contra! h
    exact ne 0 3 (by decide) (e0 s (hst.trans h)) (e0 t h)
  refine ⟨?_,hu,hl,?_⟩
  · by_contra! h
    apply ne 9 10 (by decide)
    · rw [row9,row10,ite_eq_left (by linarith),ite_eq_left (by linarith)]
      linarith
    · rw [row9,row10,ite_eq_right (by linarith),ite_eq_right (by linarith),
        ite_eq_right (by linarith)]
  · by_contra! h
    apply ne 4 7 (by decide)
    · rw [row4,row7,ite_eq_left (by linarith),ite_eq_left (by linarith)]
    · rw [row4,row7,ite_eq_right (by linarith)]
      split_ifs <;> linarith

/-- No one ray suffices. -/
theorem angular_one_ray (s : ℝ) (hs : 0 ≤ s) :
    ¬ Function.Injective (fun j => angularProfileValue j 1 s) := by
  intro hi
  have hh := (angular_two_rays s s hs le_rfl).mp (fun _ _ h => hi (congrArg Prod.fst h))
  linarith [hh.2.1,hh.2.2.1]

/-- Two interior rays distinguish all twelve profiles. -/
theorem angular_profiles_distinct :
    Function.Injective (fun j : Fin 12 => fun t : ℝ => angularProfileValue j 1 |t|) := by
  intro i j h
  apply (angular_two_rays (1/100) (49/100) (by norm_num) (by norm_num)).mpr (by norm_num)
  have eq (s : ℝ) (hs : 0 < s) : angularProfileValue i 1 s = angularProfileValue j 1 s := by
    simpa only [abs_of_pos hs] using congrFun h s
  exact Prod.ext (eq _ (by norm_num)) (eq _ (by norm_num))

end Paper20
