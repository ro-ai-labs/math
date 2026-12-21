import Paper20.ClosedFormsAndClassification

/-!
The first-quadrant support function at multiples of five. Each bit
records divisibility by one Gaussian prime, in the order 3, 3±2i,
1±4i, 1±6i. The ten direct products come in conjugate pairs.
-/

namespace Paper20
open Paper7

structure AngularLine where
  a : ℤ
  b : ℤ
  den : ℤ
  deriving DecidableEq, Repr

noncomputable def AngularLine.eval (l : AngularLine) (x y : ℝ) : ℝ :=
  (l.a*x + l.b*y) / l.den

def angularPrime (i : Fin 7) : GInt :=
  [(3,0),(3,2),(3,-2),(1,4),(1,-4),(1,6),(1,-6)].getD i.val (3,0)

def angularDivides (p z : GInt) : Bool :=
  let v := gmul z (gconj p)
  decide (v.1 % gnorm p = 0 ∧ v.2 % gnorm p = 0)

theorem angular_divides_iff (p z : GInt) (hp : p ≠ (0,0)) :
    angularDivides p z = true ↔ GDiv p z := by
  simp only [angularDivides, decide_eq_true_eq]
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨x,hx⟩ := Int.dvd_of_emod_eq_zero h1
    obtain ⟨y,hy⟩ := Int.dvd_of_emod_eq_zero h2
    have h := (gnorm_pos_iff _).mpr hp
    refine ⟨(x,y), Prod.ext ?_ ?_⟩ <;> apply mul_left_cancel₀ h.ne'
    · simp only [gnorm, gmul, gconj] at hx hy ⊢
      linear_combination p.1*hx - p.2*hy
    · simp only [gnorm, gmul, gconj] at hx hy ⊢
      linear_combination p.2*hx + p.1*hy
  · rintro ⟨q,rfl⟩
    rw [gmul_assoc, gmul_conj_self]
    simp [gmul]

private def maskBits (a b c d e f g : Bool) : Fin 128 :=
  Fin.ofNat 128 (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat +
    16*e.toNat + 32*f.toNat + 64*g.toNat)

def angularBit (m : Fin 128) (k : Fin 7) : Bool := m.val / (2^k.val) % 2 == 1

def angularMask (z : GInt) : Fin 128 :=
  let f := fun i => angularDivides (angularPrime i) z
  maskBits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)

theorem angular_mask_bit (z : GInt) (k : Fin 7) :
    angularBit (angularMask z) k = angularDivides (angularPrime k) z := by
  have check : ∀ a b c d e f g : Bool, ∀ i : Fin 7,
      angularBit (maskBits a b c d e f g) i =
        [a,b,c,d,e,f,g].getD i.val false := by decide +kernel
  unfold angularMask
  rw [check]
  fin_cases k <;> rfl

def angularDirect : List GInt :=
  [(0,-3),(0,3),(2,-3),(2,3),(3,2),(3,-2),(1,4),(1,-4),(-1,-6),(-1,6)]

def angularTag (w : GInt) : Fin 7 :=
  if w.1 = 0 then 0
  else if w.1 = 2 then (if w.2 < 0 then 1 else 2)
  else if w.1 = 3 then (if w.2 > 0 then 1 else 2)
  else if w.1 = 1 then (if w.2 > 0 then 3 else 4)
  else if w.2 < 0 then 5 else 6

def angularVector (w : GInt) : GInt := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)

def angularRow (w : GInt) : AngularLine :=
  ⟨(angularVector w).1, (angularVector w).2, 4*gnorm w⟩

def angularRows (m : Fin 128) : List AngularLine :=
  ⟨4,3,50⟩ :: ⟨0,1,4⟩ ::
    (angularDirect.filter (fun w => !angularBit m (angularTag w))).map angularRow

noncomputable def angularEnvelope (m : Fin 128) (x y : ℝ) : ℝ :=
  (angularRows m).foldr (fun l z => max |l.eval x y| z) 0

def angularFold (c : GInt) : GInt := (|c.1|, |c.2|)

noncomputable def angularSupport (c : GInt) : ℝ :=
  angularEnvelope (angularMask (angularFold c)) |(c.1 : ℝ)| |(c.2 : ℝ)|

theorem angular_envelope_le (m : Fin 128) (x y t : ℝ) (ht : 0 ≤ t)
    (h : ∀ l ∈ angularRows m, |l.eval x y| ≤ t) : angularEnvelope m x y ≤ t := by
  unfold angularEnvelope
  generalize angularRows m = rows at h ⊢
  induction rows with
  | nil => exact ht
  | cons l ls ih =>
    exact max_le (h l (.head _)) (ih fun a ha => h a (.tail _ ha))

theorem angular_line_le (m : Fin 128) (x y : ℝ) (l : AngularLine)
    (h : l ∈ angularRows m) : |l.eval x y| ≤ angularEnvelope m x y := by
  unfold angularEnvelope
  generalize angularRows m = rows at h ⊢
  induction rows with
  | nil => cases h
  | cons a ls ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · exact le_max_left _ _
    · exact le_trans (ih hl) (le_max_right _ _)

theorem angular_A_le (c : GInt) :
    (4*|(c.1 : ℝ)| + 3*|(c.2 : ℝ)|)/50 ≤ angularSupport c := by
  unfold angularSupport
  refine le_trans (le_abs_self _) ?_
  simpa [AngularLine.eval] using angular_line_le (angularMask (angularFold c))
    |(c.1 : ℝ)| |(c.2 : ℝ)| ⟨4,3,50⟩ (.head _)

theorem angular_B_le (c : GInt) : |(c.2 : ℝ)|/4 ≤ angularSupport c := by
  unfold angularSupport
  refine le_trans (le_abs_self _) ?_
  simpa [AngularLine.eval] using angular_line_le (angularMask (angularFold c))
    |(c.1 : ℝ)| |(c.2 : ℝ)| ⟨0,1,4⟩ (.tail _ (.head _))


-- Reflect the argument and the slope together. A simultaneous sign
-- change of both coordinates does not affect the absolute value.
def angularReflect (c z : GInt) : GInt :=
  if 0 ≤ c.1 ↔ 0 ≤ c.2 then z else gconj z

theorem angular_reflect_twice (c z : GInt) : angularReflect c (angularReflect c z) = z := by
  unfold angularReflect
  split <;> simp [gconj]

theorem angular_reflect_norm (c z : GInt) : gnorm (angularReflect c z) = gnorm z := by
  unfold angularReflect; split
  · rfl
  · exact gnorm_conj z

theorem angular_reflect_mul (c z w : GInt) :
    angularReflect c (gmul z w) = gmul (angularReflect c z) (angularReflect c w) := by
  unfold angularReflect; split
  · rfl
  · ext <;> simp [gconj, gmul, add_comm]

theorem angular_reflect_div (c w z : GInt) :
    GDiv (angularReflect c w) (angularReflect c z) ↔ GDiv w z := by
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨angularReflect c q, ?_⟩
    have := congrArg (angularReflect c) hq
    rwa [angular_reflect_twice, angular_reflect_mul, angular_reflect_twice] at this
  · rintro ⟨q,rfl⟩
    exact ⟨angularReflect c q, angular_reflect_mul _ _ _⟩

theorem angular_fold_div (c w : GInt) :
    GDiv (angularReflect c w) (angularFold c) ↔ GDiv w c := by
  have neg (v z : GInt) : GDiv v (gneg z) ↔ GDiv v z := by
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨gneg q, ?_⟩
      have := congrArg gneg hq
      simpa [gneg, gmul, sub_eq_add_neg, add_comm] using this
    · rintro ⟨q,rfl⟩
      exact ⟨gneg q, by ext <;> simp [gneg, gmul, sub_eq_add_neg, add_comm]⟩
  rw [← angular_reflect_div c w c]
  by_cases h : 0 ≤ c.1
  · have hh : angularFold c = angularReflect c c := by
      by_cases k : 0 ≤ c.2
      · simp [angularReflect, angularFold, h, k, abs_of_nonneg]
      · simp [angularReflect, angularFold, gconj, h, k, abs_of_nonneg, abs_of_neg (not_le.mp k)]
    rw [hh]
  · have hh : angularFold c = gneg (angularReflect c c) := by
      by_cases k : 0 ≤ c.2
      · simp [angularReflect, angularFold, gconj, gneg, h, k, abs_of_neg (not_le.mp h), abs_of_nonneg]
      · simp [angularReflect, angularFold, gneg, h, k, abs_of_neg (not_le.mp h), abs_of_neg (not_le.mp k)]
    rw [hh, neg]

theorem angular_fold_dot (c v : GInt) :
    |((c.1*v.1+c.2*v.2 : ℤ) : ℝ)| =
      |(((angularReflect c v).1 : ℝ) * |(c.1 : ℝ)| + ((angularReflect c v).2 : ℝ) * |(c.2 : ℝ)|)| := by
  simp only [← Int.cast_abs, ← Int.cast_mul, ← Int.cast_add]
  by_cases h : 0 ≤ c.1 <;> by_cases k : 0 ≤ c.2
  · simp [angularReflect, h, k, abs_of_nonneg, mul_comm]
  · simp [angularReflect, gconj, h, k, abs_of_neg (not_le.mp k), abs_of_nonneg, mul_comm]
  · simp only [angularReflect, gconj, h, k, abs_of_neg (not_le.mp h), abs_of_nonneg k,
       false_iff, not_true_eq_false, ite_false]
    rw [← abs_neg (c.1*v.1+c.2*v.2)]
    congr 2; ring
  · simp only [angularReflect, h, k, abs_of_neg (not_le.mp h), abs_of_neg (not_le.mp k),
       iff_self, ite_true]
    rw [← abs_neg (c.1*v.1+c.2*v.2)]
    congr 2; ring

private lemma angular_tag_div (w c : GInt) (hw : w ∈ angularDirect) :
    angularBit (angularMask c) (angularTag w) = false ↔ ¬ GDiv w c := by
  rw [angular_mask_bit]
  have hw0 : w ≠ (0,0) := by intro h; rw [h] at hw; exact absurd hw (by decide)
  rw [← angular_divides_iff w c hw0]
  simp only [angularDirect, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [angularTag, angularPrime, angularDivides, gmul, gconj, gnorm, List.getD] <;> omega


private lemma angular_reflect_direct (c w : GInt) (hw : w ∈ angularDirect) :
    angularReflect c w ∈ angularDirect ∧
    (angularVector (angularReflect c w) = angularReflect c (angularVector w) ∨
      angularVector (angularReflect c w) = gneg (angularReflect c (angularVector w))) := by
  unfold angularReflect
  split
  · exact ⟨hw, .inl rfl⟩
  simp only [angularDirect, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma angular_direct_eq (c w : GInt) (hw : w ∈ angularDirect) :
    |(angularRow (angularReflect c w)).eval |(c.1 : ℝ)| (|(c.2 : ℝ)|)| =
    |((c.1*(angularVector w).1 + c.2*(angularVector w).2 : ℤ) : ℝ)| /
      (4*(gnorm w : ℝ)) := by
  have hn : (0 : ℝ) ≤ gnorm w := by exact_mod_cast gnorm_nonneg w
  simp only [angularRow, AngularLine.eval, angular_reflect_norm, Int.cast_mul, Int.cast_ofNat]
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 4*(gnorm w : ℝ))]
  have hf := angular_fold_dot c (angularVector w)
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul] at hf
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hf]
  rcases (angular_reflect_direct c w hw).2 with h | h
  · rw [h]
  · rw [h]
    simp only [gneg, Int.cast_neg, neg_mul, ← neg_add, abs_neg]

/-- Every available direct contribution belongs to the support function. -/
theorem angular_direct_le (c w : GInt) (hw : w ∈ angularDirect) (hd : ¬ GDiv w c) :
    let v := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)
    |((c.1*v.1+c.2*v.2 : ℤ) : ℝ)| / (4*(gnorm w : ℝ)) ≤ angularSupport c := by
  change |((c.1*(angularVector w).1 + c.2*(angularVector w).2 : ℤ) : ℝ)| / _ ≤ _
  rw [← angular_direct_eq c w hw]
  apply angular_line_le
  have hw' := (angular_reflect_direct c w hw).1
  refine .tail _ (.tail _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hw',?_⟩, rfl⟩))
  rw [Bool.not_eq_true', angular_tag_div _ _ hw', angular_fold_div]
  exact hd

/-- To bound the support function it suffices to bound the two universal
contributions and the available direct products. -/
theorem angularSupport_le (c : GInt) (t : ℝ)
    (hA : (4*|(c.1 : ℝ)|+3*|(c.2 : ℝ)|)/50 ≤ t) (hB : |(c.2 : ℝ)|/4 ≤ t)
    (h : ∀ w ∈ angularDirect, ¬ GDiv w c →
      let v := gmul w (L4Col1 (idx8 (gadd (1,0) w)) 1)
      |((c.1*v.1+c.2*v.2 : ℤ) : ℝ)| / (4*(gnorm w : ℝ)) ≤ t) :
    angularSupport c ≤ t := by
  apply angular_envelope_le _ _ _ _ (le_trans (by positivity) hB)
  intro l hl
  simp only [angularRows, List.mem_cons, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hl
  rcases hl with rfl | rfl | ⟨w, ⟨hw,hb⟩,rfl⟩
  · simp only [AngularLine.eval, Int.cast_ofNat, abs_of_nonneg (by positivity :
      0 ≤ (4*|(c.1 : ℝ)| + 3*|(c.2 : ℝ)|)/50)]
    exact hA
  · simpa [AngularLine.eval, abs_of_nonneg (by positivity : 0 ≤ |(c.2 : ℝ)|/4)] using hB
  · have hw' := (angular_reflect_direct c w hw).1
    have hd : ¬ GDiv (angularReflect c w) c := by
      rw [← angular_fold_div, angular_reflect_twice]
      exact (angular_tag_div _ _ hw).mp hb
    have he := angular_direct_eq c _ hw'
    rw [angular_reflect_twice] at he
    rw [he]
    exact h _ hw' hd

end Paper20
