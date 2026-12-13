import TraceCriterion.ConicFibers
import TraceCriterion.ScaleSupports
import TraceCriterion.Secp256k1Order
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Four secp256k1 conics for every two distinct rotation orbits -/

open WeierstrassCurve.Affine
open scoped BigOperators

namespace TraceCriterion.RotationConics

open Secp256k1 MarkedScales ScaleSupports Results ConicFibers

variable (L : Type*) [Field L] [Algebra F L]

/-- The actual normalized conic coefficients meeting every abscissa in a
finite ground-field support at a nonsingular point. -/
def SupportFiber (s : Finset F) :=
  {c : Fin 5 → L // ∀ x ∈ s, ∃ y : L,
    (curve⁄L).Nonsingular (algebraMap F L x) y ∧ Incident c (algebraMap F L x) y}

private noncomputable def indexEquiv {s : Finset F} (e : Fin 6 ≃ s) :
    SupportFiber L s ≃ Fiber (curve⁄L) (fun i => algebraMap F L (e i).val) := by
  apply Equiv.subtypeEquivRight
  intro c
  constructor
  · intro h
    choose y hy using fun i => h (e i).val (e i).property
    exact ⟨y,fun i => (hy i).1,fun i => (hy i).2⟩
  · rintro ⟨y,hy,hi⟩ x hx
    let i := e.symm ⟨x,hx⟩
    have he : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
    exact ⟨y i, he ▸ hy i, he ▸ hi i⟩

private theorem cube_div : 3 ∣ Fintype.card F - 1 := by
  have h : 3 ∣ p-1 := ⟨(p-1)/3, by decide⟩
  simpa only [ZMod.card] using h

private theorem chart {x y : L} (h : y^2 = x^3+7) : (curve⁄L).Nonsingular x y := by
  have hd : (curve⁄L).Δ ≠ 0 := by
    change (curve.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap F L)).mpr (shortWeierstrassSeven_discriminant_ne_zero p prime (by decide) (by decide))
  apply ((curve⁄L).equation_iff_nonsingular_of_Δ_ne_zero hd).mp
  simpa [equation_iff, WeierstrassCurve.baseChange, curve, shortWeierstrassSeven, map_ofNat] using h

private theorem odd_base : Odd (Nat.card (curve⁄F).Point) := by
  have e : curve⁄F = curve := WeierstrassCurve.map_id _
  rw [e,curve_order]
  exact ⟨n/2, by decide⟩

private theorem mem_single_orbit (u : CubeOrbit F) (x : F) :
    x ∈ abscissae {u} ↔ x^3 = (u.val : F) := by simp [abscissae]

private theorem mem_pair_orbits (u v : CubeOrbit F) (x : F) :
    x ∈ abscissae {u,v} ↔ x^3 = (u.val : F) ∨ x^3 = (v.val : F) := by
  simp [abscissae]

/-- The normalized product of the horizontal lines at ordinates `a` and `b`. -/
def horizontalPair (a b : L) : Fin 5 → L := ![0,0,a*b,0,-(a+b)]

omit [Algebra F L] in
theorem incident_horizontal_pair (a b x y : L) :
    Incident (horizontalPair L a b) x y ↔ y = a ∨ y = b := by
  change y^2 + (0*x + -(a+b))*y + (0*x^2 + 0*x + a*b) = 0 ↔ y = a ∨ y = b
  rw [show y^2 + (0*x + -(a+b))*y + (0*x^2 + 0*x + a*b) = (y-a)*(y-b) by ring,
    mul_eq_zero,sub_eq_zero,sub_eq_zero]

/-- Every distinct pair of cubed-abscissa orbits has four normalized conics,
over any extension containing square roots of the two relevant ordinates squared. -/
theorem orbit_pair_four_of_roots [DecidableEq L] (u v : CubeOrbit F) (hne : u ≠ v)
    {a b : L} (ha : a^2 = algebraMap F L (u.val : F)+7)
    (hb : b^2 = algebraMap F L (v.val : F)+7) :
    Nat.card (SupportFiber L (abscissae {u,v})) = 4 := by
  classical
  let s := abscissae {u,v}
  have hs : s.card = 6 := by rw [abscissae_card _ cube_div, Finset.card_pair hne]
  let e : Fin 6 ≃ s := (Finset.equivFinOfCardEq hs).symm
  let x (i : Fin 6) : F := (e i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  let t := Finset.univ.filter fun i => (x i)^3 = (u.val : F)
  have he : t.card = (abscissae {u}).card := by
    apply Finset.card_nbij x
    · exact fun i hi => (mem_single_orbit u _).mpr (Finset.mem_filter.mp hi).2
    · exact hx.injOn
    · intro z hz
      have hh := (mem_single_orbit u z).mp hz
      have hzs := (mem_pair_orbits u v z).mpr (Or.inl hh)
      let i := e.symm ⟨z,hzs⟩
      have heq : x i = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hzs⟩)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq.symm ▸ hh⟩,heq⟩
  have ht : t.card = 3 := by rw [he,abscissae_card _ cube_div, Finset.card_singleton]
  let y (i) := if i ∈ t then a else b
  let z := algebraMap F L ∘ x
  have hy (i) : (curve⁄L).Nonsingular (z i) (y i) := by
    apply chart
    have hxu := (mem_pair_orbits u v (x i)).mp (e i).property
    change (if i ∈ t then a else b)^2 = (algebraMap F L (x i))^3+7
    rw [← map_pow]
    by_cases h : i ∈ t
    · rw [ite_eq_left h, (Finset.mem_filter.mp h).2, ha]
    · have hnot : (x i)^3 ≠ (u.val : F) := fun hh => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      rw [ite_eq_right h, hxu.resolve_left hnot, hb]
  let c := horizontalPair L a b
  have hi (i) : Incident c (z i) (y i) := by
    rw [incident_horizontal_pair]
    by_cases h : i ∈ t <;> simp [y,h]
  have hz := (conic_exists_iff_sum_zero (curve⁄L) z y ((algebraMap F L).injective.comp hx) hy).mp ⟨c,hi⟩
  have hline := (line_card_sum (curve⁄L) (fun i : t => z i) (fun i : t => y i)
    (((algebraMap F L).injective.comp hx).comp Subtype.val_injective) (fun i => hy i) 0 a
    (fun i => by simp [y,i.property])).2
  have htr : ∑ i ∈ t, Point.some _ _ (hy i) = 0 :=
    (Finset.sum_coe_sort t (fun i => Point.some _ _ (hy i))) ▸ hline (by rwa [Fintype.card_coe])
  rw [Nat.card_congr (indexEquiv L e)]
  change Nat.card (Fiber (curve⁄L) (algebraMap F L ∘ x)) = 4
  rw [odd_order_conic_card curve odd_base x y hx hy hz,
    ite_eq_left ⟨t,ht,htr⟩]

private def sign (a : L) (s : Bool) : L := if s then -a else a

omit [Algebra F L] in
private theorem sign_sq (a : L) (s : Bool) : (sign L a s)^2 = a^2 := by
  cases s <;> simp [sign]

private theorem sign_inj (a : L) (ha : a ≠ 0) : Function.Injective (sign L a) := by
  have two : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap F L)).mpr (by decide : (2 : F) ≠ 0)
  have hn : -a ≠ a := by
    intro he
    apply mul_ne_zero two ha
    linear_combination -he
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (hn h.symm).elim
  · exact (hn h).elim
  · rfl

private theorem root_ne_zero (u : CubeOrbit F) {a : L}
    (ha : a^2 = algebraMap F L (u.val : F)+7) : a ≠ 0 := by
  obtain ⟨z,hz⟩ := u.property
  have hh : (z:F)^3 = (u.val:F) := congrArg Units.val hz
  have h : 7 + (z:F)^3 ≠ 0 := left_ne_zero_of_mul (scaled_sextic_ne_zero 1 z)
  intro h0
  apply h
  apply (algebraMap F L).injective
  rw [map_add,hh,map_ofNat,map_zero]
  rw [h0,zero_pow (by decide)] at ha
  exact (add_comm _ _).trans ha.symm

private def productLift (u v : CubeOrbit F) (a b : L)
    (ha : a^2 = algebraMap F L (u.val:F)+7)
    (hb : b^2 = algebraMap F L (v.val:F)+7) : SupportFiber L (abscissae {u,v}) := by
  refine ⟨horizontalPair L a b,fun x hx => ?_⟩
  rcases (mem_pair_orbits u v x).mp hx with h | h
  · exact ⟨a,chart L (by rw [← map_pow,h,ha]),(incident_horizontal_pair L _ _ _ _).mpr (Or.inl rfl)⟩
  · exact ⟨b,chart L (by rw [← map_pow,h,hb]),(incident_horizontal_pair L _ _ _ _).mpr (Or.inr rfl)⟩

/-- Each lift is the product of exactly one horizontal line over each orbit.
The two signs can be chosen independently. -/
theorem orbit_pair_horizontal (u v : CubeOrbit F) (hne : u ≠ v) {a b : L}
    (ha : a^2 = algebraMap F L (u.val : F)+7) (hb : b^2 = algebraMap F L (v.val : F)+7)
    (c : SupportFiber L (abscissae {u,v})) :
    ∃! ab : L × L, ab.1^2 = algebraMap F L (u.val : F)+7 ∧
      ab.2^2 = algebraMap F L (v.val : F)+7 ∧ c.val = horizontalPair L ab.1 ab.2 := by
  classical
  have dif {a' b' : L} (h₁ : a'^2 = algebraMap F L (u.val:F)+7)
      (h₂ : b'^2 = algebraMap F L (v.val:F)+7) : a' ≠ b' := by
    intro he
    apply hne
    exact Subtype.ext (Units.ext ((algebraMap F L).injective (add_right_cancel
      (h₁.symm.trans ((congrArg (fun z:L => z^2) he).trans h₂)))))
  have uniq {a' b' a'' b'' : L} (haa : a'^2 = algebraMap F L (u.val:F)+7)
      (hbb : b''^2 = algebraMap F L (v.val:F)+7)
      (he : horizontalPair L a' b' = horizontalPair L a'' b'') : a'=a'' ∧ b'=b'' := by
    have hh := (incident_horizontal_pair L a' b' 0 a').mpr (Or.inl rfl)
    rw [he,incident_horizontal_pair] at hh
    have h := hh.resolve_right (dif haa hbb)
    have hg := congrFun he 4
    change -(a'+b') = -(a''+b'') at hg
    exact ⟨h,add_left_cancel (h ▸ neg_injective hg)⟩
  let f (z : Bool × Bool) := productLift L u v (sign L a z.1) (sign L b z.2)
    ((sign_sq L a _).trans ha) ((sign_sq L b _).trans hb)
  have hc := orbit_pair_four_of_roots L u v hne ha hb
  let : Finite (SupportFiber L (abscissae {u,v})) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have bij : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    refine ⟨fun x y he => ?_, by rw [hc,Nat.card_prod,Nat.card_eq_fintype_card]; decide⟩
    obtain ⟨hx,hy⟩ := uniq ((sign_sq L a x.1).trans ha) ((sign_sq L b y.2).trans hb)
      (congrArg Subtype.val he)
    exact Prod.ext (sign_inj L a (root_ne_zero L u ha) hx) (sign_inj L b (root_ne_zero L v hb) hy)
  obtain ⟨z,hz⟩ := bij.2 c
  have hc' : c.val = horizontalPair L (sign L a z.1) (sign L b z.2) := (congrArg Subtype.val hz).symm
  refine ⟨(sign L a z.1, sign L b z.2),⟨(sign_sq L _ _).trans ha,(sign_sq L _ _).trans hb,hc'⟩,?_⟩
  rintro ⟨a',b'⟩ ⟨ha',_,he⟩
  obtain ⟨h₁,h₂⟩ := uniq ha' ((sign_sq L _ _).trans hb) (he.symm.trans hc')
  exact Prod.ext h₁ h₂

/-- Over an algebraically closed ordinate field every pair of distinct
secp256k1 rotation orbits has exactly four geometric conic lifts. -/
theorem orbit_pair_four [IsAlgClosed L] (u v : CubeOrbit F) (hne : u ≠ v) :
    Nat.card (SupportFiber L (abscissae {u,v})) = 4 := by
  classical
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L (u.val : F)+7) (n := 2) (by decide)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L (v.val : F)+7) (n := 2) (by decide)
  exact orbit_pair_four_of_roots L u v hne ha hb

/-- All four lifts already occur over the quadratic field: every ground-field
value is a square after extending to cardinality `p²`. -/
theorem orbit_pair_four_quadratic [Fintype L] (hL : Fintype.card L = p^2)
    (u v : CubeOrbit F) (hne : u ≠ v) : Nat.card (SupportFiber L (abscissae {u,v})) = 4 := by
  classical
  have hsqrt (z : F) : ∃ a : L, a^2 = algebraMap F L z := by
    have hh : IsSquare (algebraMap F L z) := by
      by_cases h : ringChar L = 2
      · exact FiniteField.isSquare_of_char_two h _
      by_cases hz : z = 0
      · simp [hz]
      rw [FiniteField.isSquare_iff h ((map_ne_zero (algebraMap F L)).mpr hz), hL,
        show p^2/2 = (p-1)*((p+1)/2) by decide, pow_mul, ← map_pow,
        ZMod.pow_card_sub_one_eq_one hz, map_one, one_pow]
    obtain ⟨a,ha⟩ := hh
    exact ⟨a,by simpa [pow_two] using ha.symm⟩
  obtain ⟨a,ha⟩ := hsqrt ((u.val : F)+7)
  obtain ⟨b,hb⟩ := hsqrt ((v.val : F)+7)
  exact orbit_pair_four_of_roots L u v hne (a := a) (b := b) (by simpa only [map_add, map_ofNat] using ha) (by simpa only [map_add, map_ofNat] using hb)


/-- The selected conic has both a rational and a nonrational signed intersection. -/
def Mixed {s : Finset F} (c : SupportFiber L s) : Prop :=
  (∃ x ∈ s, ∃ y : L, (curve⁄L).Nonsingular (algebraMap F L x) y ∧
    Incident c.val (algebraMap F L x) y ∧ y ∈ Set.range (algebraMap F L)) ∧
  (∃ x ∈ s, ∃ y : L, (curve⁄L).Nonsingular (algebraMap F L x) y ∧
    Incident c.val (algebraMap F L x) y ∧ y ∉ Set.range (algebraMap F L))

private theorem ordinate_in_base {x : F} {y : L} (h : (curve⁄L).Nonsingular (algebraMap F L x) y) :
    y ∈ Set.range (algebraMap F L) ↔ IsSquare (7+x^3) := by
  let j := algebraMap F L
  have he : y^2 = j (7+x^3) := by
    have hh := ((curve⁄L).equation_iff _ _).mp h.1
    simpa [j, WeierstrassCurve.baseChange, curve, shortWeierstrassSeven, map_ofNat, add_comm] using hh
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z,j.injective ?_⟩
    rw [map_mul, ← pow_two]
    exact he.symm
  · rintro ⟨z,hz⟩
    have he' : y^2 = (j z)^2 := by rw [he,hz,map_mul,pow_two]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h | h
    · exact ⟨z,h.symm⟩
    · exact ⟨-z,by rw [map_neg]; exact h.symm⟩

private theorem type_on_pair (u v : CubeOrbit F) (c : SupportFiber L (abscissae {u,v}))
    (test : Prop → Prop) :
    (∃ x ∈ abscissae {u,v}, ∃ y : L, (curve⁄L).Nonsingular (algebraMap F L x) y ∧
      Incident c.val (algebraMap F L x) y ∧ test (y ∈ Set.range (algebraMap F L))) ↔
    test (IsSquare (7+(u.val : F))) ∨ test (IsSquare (7+(v.val : F))) := by
  constructor
  · rintro ⟨x,hx,y,hy,_,ht⟩
    rw [ordinate_in_base L hy] at ht
    rcases (mem_pair_orbits u v x).mp hx with h | h
    · exact Or.inl (h ▸ ht)
    · exact Or.inr (h ▸ ht)
  · intro h
    have lift (w : CubeOrbit F) (hw : w = u ∨ w = v) (ht : test (IsSquare (7+(w.val : F)))) :
        ∃ x ∈ abscissae {u,v}, ∃ y : L, (curve⁄L).Nonsingular (algebraMap F L x) y ∧
          Incident c.val (algebraMap F L x) y ∧ test (y ∈ Set.range (algebraMap F L)) := by
      obtain ⟨z,hz⟩ := w.property
      have he : (z:F)^3 = (w.val:F) := congrArg Units.val hz
      have hzs : (z:F) ∈ abscissae {u,v} := by
        apply (mem_pair_orbits u v _).mpr
        rcases hw with rfl | rfl
        exacts [Or.inl he, Or.inr he]
      obtain ⟨y,hy,hi⟩ := c.property z hzs
      refine ⟨z,hzs,y,hy,hi,?_⟩
      rwa [ordinate_in_base L hy, he]
    exact h.elim (lift u (Or.inl rfl)) (lift v (Or.inr rfl))

/-- All four conics are mixed exactly when the two orbit values have
opposite quadratic characters. -/
theorem mixed_iff_opposite_squares (u v : CubeOrbit F) (c : SupportFiber L (abscissae {u,v})) :
    Mixed L c ↔ ¬ (IsSquare (7+(u.val : F)) ↔ IsSquare (7+(v.val : F))) := by
  classical
  apply (and_congr (type_on_pair L u v c id) (type_on_pair L u v c Not)).trans
  simp only [id_eq]
  tauto

/-- Count starting orbits by existence of an actual mixed conic at the
prescribed relative scale. -/
noncomputable def geometricMarked (relative : CubeOrbit F) : ℕ :=
  Nat.card {u : CubeOrbit F // ∃ c : SupportFiber L (abscissae {u,relative*u}), Mixed L c}

/-- The character count used in the trace and scale computations is exactly
the count from geometric conic incidence at every admissible scale. -/
theorem geometricMarked_eq [IsAlgClosed L] (relative : CubeOrbit F) (hr : relative ≠ 1) :
    geometricMarked L relative = marked (7 : F) relative := by
  classical
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro u
  constructor
  · rintro ⟨c,hc⟩
    exact (mixed_iff_opposite_squares L u _ c).mp hc
  · intro h
    have hn : u ≠ relative*u := by
      intro he
      have h : 1*u = relative*u := (one_mul u).trans he
      exact hr (mul_right_cancel h).symm
    have hh := orbit_pair_four L u (relative*u) hn
    obtain ⟨c⟩ := (Nat.card_pos_iff.mp (by rw [hh]; decide)).1
    exact ⟨c,(mixed_iff_opposite_squares L u _ c).mpr h⟩

/-- The two colliding cubed-abscissa ratios have the same exact number of
starting orbits admitting a mixed normalized conic. -/
theorem geometric_marked_collision [IsAlgClosed L] :
    geometricMarked L StandardCollision.minusOne = StandardCount.commonMarkedCount ∧
    geometricMarked L StandardCollision.fiveFourths = StandardCount.commonMarkedCount := by
  have hn : StandardCollision.minusOne ≠ 1 := by
    intro he
    have h := congrArg (fun u : CubeOrbit F => (u.val : F)) he
    rw [StandardCollision.minusOne_val] at h
    exact (by decide : (-1 : F) ≠ 1) h
  have hn' : StandardCollision.fiveFourths ≠ 1 := by
    intro he
    have h := congrArg (fun u : CubeOrbit F => (u.val : F)) he
    rw [StandardCollision.fiveFourths_val] at h
    exact (by decide +kernel : (5/4 : F) ≠ 1) h
  rw [geometricMarked_eq L _ hn, geometricMarked_eq L _ hn']
  exact StandardCount.exact_marked_counts

end TraceCriterion.RotationConics
