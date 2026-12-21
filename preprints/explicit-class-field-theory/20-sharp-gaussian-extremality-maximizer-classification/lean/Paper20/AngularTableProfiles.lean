import Paper20.AngularTableWeights

/-!
The twelve homogeneous profiles. Each knot is stored as the primitive
ray (q,p) at slope p/q. For a profile with one knot the two entries
coincide and the middle interval is empty. Domination of a linear form
on a sector reduces to two integer comparisons on its boundary rays.
-/

namespace Paper20
open Paper7

structure AngularProfile where
  first : AngularLine
  middle : AngularLine
  left : GInt
  right : GInt

def angularLast : AngularLine := ⟨0,1,4⟩

private def twoPieces (l : AngularLine) (u : GInt) : AngularProfile :=
  ⟨l, angularLast, u, u⟩

/-- The numerators use the same integer scaling as the split rows. -/
def angularProfile (j : Fin 12) : AngularProfile :=
  let A : AngularLine := ⟨4,3,50⟩
  let C : AngularLine := ⟨3,3,36⟩
  let Dp : AngularLine := ⟨5,1,52⟩
  let Dm : AngularLine := ⟨5,-1,52⟩
  let H : AngularLine := ⟨4,6,52⟩
  let Fp : AngularLine := ⟨8,2,68⟩
  let Fm : AngularLine := ⟨8,-2,68⟩
  let Gp : AngularLine := ⟨12,2,148⟩
  let Gm : AngularLine := ⟨12,-2,148⟩
  match j.val with
  | 0 => ⟨Fp, H, (19,9), (7,4)⟩
  | 1 => ⟨Fm, H, (32,9), (7,4)⟩
  | 2 => ⟨Dp, H, (5,1), (7,4)⟩
  | 3 => twoPieces Fp (15,8)
  | 4 => ⟨Fm, C, (23,7), (2,1)⟩
  | 5 => ⟨Dm, C, (8,1), (2,1)⟩
  | 6 => twoPieces C (2,1)
  | 7 => twoPieces Fm (19,8)
  | 8 => ⟨Dm, A, (103,21), (19,8)⟩
  | 9 => ⟨Gp, A, (43,1), (19,8)⟩
  | 10 => ⟨Gm, A, (68,1), (19,8)⟩
  | _ => twoPieces A (19,8)

noncomputable def angularProfileValue (j : Fin 12) (x y : ℝ) : ℝ :=
  let p := angularProfile j
  if p.left.1*y ≤ p.left.2*x then p.first.eval x y
  else if p.right.1*y ≤ p.right.2*x then p.middle.eval x y
  else angularLast.eval x y

def AngularLine.dot (l : AngularLine) (z : GInt) : ℤ := l.a*z.1 + l.b*z.2

-- Equality on the indicated rays, and strict increase of slopes there.
theorem angular_profile_knots (j : Fin 12) :
    let p := angularProfile j
    0 < p.left.1 ∧ 0 < p.left.2 ∧ 0 < p.right.1 ∧ 0 < p.right.2 ∧
    0 < p.first.den ∧ 0 < p.middle.den ∧
    p.first.dot p.left * p.middle.den = p.middle.dot p.left * p.first.den ∧
    p.first.b * p.middle.den < p.middle.b * p.first.den ∧
    p.middle.dot p.right * angularLast.den = angularLast.dot p.right * p.middle.den ∧
    ((p.left = p.right ∧ p.middle = angularLast) ∨
      (p.left.2 * p.right.1 < p.right.2 * p.left.1 ∧
       p.middle.b * angularLast.den < angularLast.b * p.middle.den)) := by
  revert j; decide +kernel

private def atRay (l k : AngularLine) (z : GInt) : Bool :=
  decide (|l.dot z| * k.den ≤ k.dot z * l.den)

/-- Integer endpoint certificate for a signed linear form. -/
def angularFits (j : Fin 12) (l : AngularLine) : Bool :=
  let p := angularProfile j
  decide (0 < l.den) &&
  atRay l p.first (1,0) && atRay l p.first p.left &&
  atRay l p.middle p.left && atRay l p.middle p.right &&
  atRay l angularLast p.right && atRay l angularLast (0,1)

private lemma at_ray {l k : AngularLine} (hl : 0 < l.den) (hk : 0 < k.den)
    {z : GInt} (h : atRay l k z = true) :
    |l.eval z.1 z.2| ≤ k.eval z.1 z.2 := by
  have ha : (0 : ℝ) < l.den := by exact_mod_cast hl
  have hb : (0 : ℝ) < k.den := by exact_mod_cast hk
  unfold AngularLine.eval
  rw [abs_div, abs_of_pos ha, div_le_div_iff₀ ha hb]
  exact_mod_cast (of_decide_eq_true h : |l.dot z| * k.den ≤ k.dot z * l.den)

private lemma on_cone {l k : AngularLine} {u v : GInt} {x y : ℝ}
    (hu : |l.eval u.1 u.2| ≤ k.eval u.1 u.2)
    (hv : |l.eval v.1 v.2| ≤ k.eval v.1 v.2)
    (hd : u.2*v.1 < v.2*u.1)
    (ha : u.2*x ≤ u.1*y) (hb : v.1*y ≤ v.2*x) :
    |l.eval x y| ≤ k.eval x y := by
  let a := (v.2 : ℝ)*x - v.1*y
  let b := (u.1 : ℝ)*y - u.2*x
  let d := (v.2 : ℝ)*u.1 - u.2*v.1
  have hp : 0 < d := sub_pos.mpr (by exact_mod_cast hd)
  have he (f : AngularLine) :
      d * f.eval x y = a * f.eval u.1 u.2 + b * f.eval v.1 v.2 := by
    unfold AngularLine.eval a b d
    ring
  have h1 : 0 ≤ a := sub_nonneg.mpr hb
  have h2 : 0 ≤ b := sub_nonneg.mpr ha
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, he, he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
  exact add_le_add (mul_le_mul_of_nonneg_left hu h1) (mul_le_mul_of_nonneg_left hv h2)

/-- A finite certificate controls all real directions in the closed quadrant. -/
theorem angular_fits_bound (j : Fin 12) (l : AngularLine) (h : angularFits j l = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |l.eval x y| ≤ angularProfileValue j x y := by
  have hh := angular_profile_knots j
  obtain ⟨_,hL,hR,_,hf,hm,_,_,_,hr⟩ := hh
  simp only [angularFits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,ha⟩,hb⟩,hc⟩,hd⟩,he⟩,hg⟩ := h
  have hB : 0 < angularLast.den := by decide
  unfold angularProfileValue
  dsimp only
  split
  · rename_i h
    exact on_cone (at_ray hl hf ha) (at_ray hl hf hb) (by simpa using hL)
      (by simpa using hy) h
  rename_i h
  split
  · rename_i h'
    rcases hr with ⟨heq,_⟩ | ⟨ht,_⟩
    · rw [heq] at h; contradiction
    exact on_cone (at_ray hl hm hc) (at_ray hl hm hd) ht (le_of_not_ge h) h'
  · rename_i h'
    exact on_cone (at_ray hl hB he) (at_ray hl hB hg) (by simpa using hR)
      (le_of_not_ge h') (by simpa using hx)


private def opposite (l : AngularLine) : AngularLine := ⟨-l.a, -l.b, l.den⟩

set_option maxHeartbeats 8000000 in
private theorem mask_check (m : Fin 128) :
    let j := angularProfileIndex m
    let p := angularProfile j
    let rows := angularRows m
    rows.all (angularFits j) = true ∧
    (p.first ∈ rows ∨ opposite p.first ∈ rows) ∧
    (p.middle ∈ rows ∨ opposite p.middle ∈ rows) := by
  revert m; decide +kernel

/-- All 128 masks give the stated two- or three-piece support functions,
including on the axes and at the common boundary of adjacent sectors. -/
theorem angular_profile_eq (m : Fin 128) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    angularEnvelope m x y = angularProfileValue (angularProfileIndex m) x y := by
  obtain ⟨hf,ha,hb⟩ := mask_check m
  have up (l : AngularLine) (hl : l ∈ angularRows m) :
      |l.eval x y| ≤ angularProfileValue (angularProfileIndex m) x y :=
    angular_fits_bound _ _ (List.all_eq_true.mp hf _ hl) x y hx hy
  have hB : angularLast ∈ angularRows m := .tail _ (.head _)
  apply le_antisymm (angular_envelope_le m x y _ ((abs_nonneg _).trans (up _ hB)) up)
  have attained (l : AngularLine) (hl : l ∈ angularRows m ∨ opposite l ∈ angularRows m) :
      l.eval x y ≤ angularEnvelope m x y := by
    refine (le_abs_self _).trans ?_
    rcases hl with h | h
    · exact angular_line_le m x y l h
    · have he : (opposite l).eval x y = -l.eval x y := by
        simp only [AngularLine.eval, opposite, Int.cast_neg]; ring
      rw [← abs_neg, ← he]
      exact angular_line_le m x y _ h
  unfold angularProfileValue
  dsimp only
  split
  · exact attained _ ha
  split
  · exact attained _ hb
  · exact attained _ (.inl hB)

theorem angular_support_profile (c : GInt) :
    angularSupport c = angularProfileValue (angularProfileIndex (angularMask (angularFold c)))
      |(c.1 : ℝ)| |(c.2 : ℝ)| :=
  angular_profile_eq _ _ _ (abs_nonneg _) (abs_nonneg _)

end Paper20
