import TraceCriterion.ConicFibers
import TraceCriterion.SectionCounts

/-! # Mixed conics and the two Frobenius subgroups -/

open WeierstrassCurve.Affine
open scoped BigOperators

namespace TraceCriterion.FrobeniusSections

open ConicFibers SectionCounts

section Groups
variable {G : Type*} [AddCommGroup G] (φ : G →+ G)

/-- The fixed subgroup of an endomorphism. -/
def plus : AddSubgroup G := φ.eqLocus (AddMonoidHom.id G)

/-- The subgroup on which the endomorphism acts by negation. -/
def minus : AddSubgroup G := φ.eqLocus (-AddMonoidHom.id G)

theorem mem_plus {P : G} : P ∈ plus φ ↔ φ P = P := Iff.rfl
theorem mem_minus {P : G} : P ∈ minus φ ↔ φ P = -P := Iff.rfl

def liftSet (H : AddSubgroup G) (s : Finset H) : Finset G :=
  s.map (Function.Embedding.subtype _)

lemma lift_mem {H : AddSubgroup G} {s : Finset H} {z : G} :
    z ∈ liftSet H s ↔ ∃ a ∈ s, (a : G) = z := Finset.mem_map

private lemma signFree_lift {H : AddSubgroup G} {s : Finset H} (hs : ∀ a ∈ s, -a ∉ s) :
    ∀ x ∈ liftSet H s, -x ∉ liftSet H s := by
  rintro _ hx hn
  obtain ⟨a,ha,rfl⟩ := lift_mem.mp hx
  obtain ⟨b,hb,he⟩ := lift_mem.mp hn
  exact hs a ha ((Subtype.ext he : b = -a) ▸ hb)

lemma sum_lift {H : AddSubgroup G} (s : Finset H) :
    ∑ x ∈ liftSet H s, x = ((∑ x ∈ s, x : H) : G) := by
  rw [← H.subtype_apply, map_sum]
  simp [liftSet]

private lemma cross {s : Finset (plus φ)} (hs : ∀ a ∈ s, -a ∉ s) {x : G}
    (hx : x ∈ liftSet (plus φ) s) (hm : x ∈ minus φ) : False := by
  obtain ⟨a,ha,rfl⟩ := lift_mem.mp hx
  have he : (a : G) = -(a : G) := (mem_plus φ |>.mp a.property).symm.trans ((mem_minus φ).mp hm)
  exact hs a ha ((Subtype.ext he : a = -a) ▸ ha)

variable [DecidableEq G]
def joined (p : Finset (plus φ) × Finset (minus φ)) : Finset G :=
  liftSet _ p.1 ∪ liftSet _ p.2

lemma joined_free {p : Finset (plus φ) × Finset (minus φ)}
    (hp : ∀ a ∈ p.1, -a ∉ p.1) (hm : ∀ b ∈ p.2, -b ∉ p.2) :
    ∀ x ∈ joined φ p, -x ∉ joined φ p := by
  intro x hx hn
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hn with hn | hn
  · exact signFree_lift hp _ hx hn
  · obtain ⟨b,_,he⟩ := lift_mem.mp hn
    exact cross φ hp hx (by simpa only [he,neg_neg] using (minus φ).neg_mem b.property)
  · obtain ⟨b,_,rfl⟩ := lift_mem.mp hx
    exact cross φ hp hn ((minus φ).neg_mem b.property)
  · exact signFree_lift hm _ hx hn

omit [DecidableEq G] in
lemma joined_disjoint {p : Finset (plus φ) × Finset (minus φ)} (hp : ∀ a ∈ p.1, -a ∉ p.1) :
    Disjoint (liftSet _ p.1) (liftSet _ p.2) := by
  apply Finset.disjoint_left.mpr
  intro x hx hm
  obtain ⟨b,_,rfl⟩ := lift_mem.mp hm
  exact cross φ hp hx b.property

lemma joined_plus {p : Finset (plus φ) × Finset (minus φ)} (hm : ∀ b ∈ p.2, -b ∉ p.2)
    (a : plus φ) : a.val ∈ joined φ p ↔ a ∈ p.1 := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨b,hb,he⟩ := lift_mem.mp h
      exact (Subtype.ext he : b = a) ▸ hb
    · obtain ⟨b,hb,he⟩ := lift_mem.mp h
      have hfix : φ b.val = b.val := he ▸ (mem_plus φ).mp a.property
      have hneg : φ b.val = -b.val := (mem_minus φ).mp b.property
      exact (hm b hb ((Subtype.ext (hfix.symm.trans hneg) : b = -b) ▸ hb)).elim
  · exact fun h => Finset.mem_union_left _ (lift_mem.mpr ⟨a,h,rfl⟩)

lemma joined_minus {p : Finset (plus φ) × Finset (minus φ)} (hp : ∀ a ∈ p.1, -a ∉ p.1)
    (b : minus φ) : b.val ∈ joined φ p ↔ b ∈ p.2 := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (cross φ hp h b.property).elim
    · obtain ⟨a,ha,he⟩ := lift_mem.mp h
      exact (Subtype.ext he : a = b) ▸ ha
  · exact fun h => Finset.mem_union_right _ (lift_mem.mpr ⟨b,h,rfl⟩)

end Groups

section Curve
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

private def xCoord : W.Point → K
  | .zero => 0
  | .some x _ _ => x

private def yCoord : W.Point → K
  | .zero => 0
  | .some _ y _ => y

/-- Affine incidence excludes the identity point. -/
def meets (c : Fin 5 → K) : W.Point → Prop
  | .zero => False
  | .some x y _ => Incident c x y

omit [DecidableEq K] in
private lemma coordinates (P : W.Point) (h : P ≠ 0) : W.Nonsingular (xCoord W P) (yCoord W P) := by
  cases P with
  | zero => exact (h rfl).elim
  | some _ _ hp => exact hp

omit [DecidableEq K] in
private lemma recover (P : W.Point) (h : P ≠ 0) :
    Point.some _ _ (coordinates W P h) = P := by
  cases P with
  | zero => exact (h rfl).elim
  | some => rfl

private theorem enumerate (s : Finset W.Point) (hs : s.card = 6) (hf : ∀ P ∈ s, -P ∉ s) :
    ∃ (x y : Fin 6 → K) (hy : ∀ i, W.Nonsingular (x i) (y i)), Function.Injective x ∧
      (∑ i, Point.some _ _ (hy i)) = ∑ P ∈ s, P ∧
      (∀ P, P ∈ s ↔ ∃ i, Point.some _ _ (hy i) = P) := by
  classical
  let e : Fin 6 ≃ s := (Finset.equivFinOfCardEq hs).symm
  let pt (i : Fin 6) : W.Point := (e i).val
  have mem (i) : pt i ∈ s := (e i).property
  have nz (i) : pt i ≠ 0 := by
    intro he
    exact hf _ (mem i) (by rw [he,neg_zero,←he]; exact mem i)
  let x (i) := xCoord W (pt i)
  let y (i) := yCoord W (pt i)
  have hy (i) : W.Nonsingular (x i) (y i) := coordinates W _ (nz i)
  have eqpt (i) : Point.some _ _ (hy i) = pt i := recover W (pt i) (nz i)
  have hx : Function.Injective x := by
    intro i j h
    rcases (Point.X_eq_iff (h₁ := hy i) (h₂ := hy j)).mp h with h | h
    · exact e.injective (Subtype.ext ((eqpt i).symm.trans (h.trans (eqpt j))))
    · rw [eqpt,eqpt] at h
      exact (hf _ (mem j) (h ▸ mem i)).elim
  refine ⟨x,y,hy,hx,?_,?_⟩
  · simp only [eqpt,pt,e.sum_comp]
    exact Finset.sum_coe_sort s (fun P => P)
  · intro P
    simp only [eqpt]
    constructor
    · intro h; exact ⟨e.symm ⟨_,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨_,h⟩)⟩
    · rintro ⟨i,rfl⟩; exact mem i

/-- A sign-free six-element subset supports a unique normalized conic when
its sum vanishes. The six points exhaust its affine intersection. -/
theorem conic_of_finset (s : Finset W.Point) (hs : s.card = 6)
    (hf : ∀ P ∈ s, -P ∉ s) (hz : ∑ P ∈ s, P = 0) :
    ∃! c : Fin 5 → K, ∀ P, meets W c P ↔ P ∈ s := by
  obtain ⟨x,y,hy,hx,hsum,hmem⟩ := enumerate W s hs hf
  obtain ⟨c,hc,hu⟩ := six_zero_sum_unique_conic W x y hx hy (hsum.trans hz)
  refine ⟨c,fun P => ⟨?_,?_⟩,?_⟩
  · intro h
    cases P with
    | zero => exact h.elim
    | some a b hab =>
      obtain ⟨i,hi,hj⟩ := six_exhaust_incidence W x y hx hy c hc hab h
      exact (hmem _).mpr ⟨i,(Point.some.injEq ..).mpr ⟨hi,hj⟩⟩
  · rintro h
    obtain ⟨i,rfl⟩ := (hmem _).mp h
    exact hc i
  · intro d hd
    exact hu d (fun i => (hd _).mpr ((hmem _).mpr ⟨i,rfl⟩))

theorem sum_zero_of_conic (s : Finset W.Point) (hs : s.card = 6)
    (hf : ∀ P ∈ s, -P ∉ s) (c : Fin 5 → K) (hc : ∀ P ∈ s, meets W c P) :
    ∑ P ∈ s, P = 0 := by
  obtain ⟨x,y,hy,hx,hsum,hmem⟩ := enumerate W s hs hf
  rw [←hsum]
  exact (conic_exists_iff_sum_zero W x y hx hy).mp ⟨c,fun i => hc _ ((hmem _).mpr ⟨i,rfl⟩)⟩
end Curve

section Pairing
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
variable (φ : W.Point →+ W.Point)
variable [Fintype (plus φ)] [Fintype (minus φ)]

/-- The actual intersection points of a conic in the two subgroups. -/
noncomputable def intersections (c : Fin 5 → K) : Finset (plus φ) × Finset (minus φ) := by
  classical
  exact (Finset.univ.filter fun P => meets W c P.val,
    Finset.univ.filter fun P => meets W c P.val)

lemma intersections_plus (c : Fin 5 → K) (P : plus φ) :
    P ∈ (intersections W φ c).1 ↔ meets W c P.val := by simp [intersections]
lemma intersections_minus (c : Fin 5 → K) (P : minus φ) :
    P ∈ (intersections W φ c).2 ↔ meets W c P.val := by simp [intersections]

/-- Normalized coefficient tuples with mixed, nonbranch affine intersection,
six distinct abscissae, and prescribed rational and antirational subtotals.
All intersection points are required to lie in the two indicated groups. -/
def MixedConics (T : plus φ) (U : minus φ) :=
  {c : Fin 5 → K //
    (∀ P, meets W c P → P ∈ plus φ ∨ P ∈ minus φ) ∧
    (intersections W φ c) ∈ mixedBlocks 6 T U}

omit [Fintype (plus φ)] [Fintype (minus φ)] in
private lemma common_neg {T : plus φ} {U : minus φ} (h : T.val = U.val) :
    T.val = -U.val := (mem_plus φ |>.mp T.property).symm.trans
      ((congrArg φ h).trans ((mem_minus φ).mp U.property))

private lemma block_conic {T : plus φ} {U : minus φ} (h : T.val = U.val)
    {p : Finset (plus φ) × Finset (minus φ)} (hp : p ∈ mixedBlocks 6 T U) :
    ∃! c : Fin 5 → K, ∀ P, meets W c P ↔ P ∈ joined φ p := by
  classical
  obtain ⟨_,_,hc,hp,hm⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨_,hsp,hp⟩ := mem_configurations.mp hp
  obtain ⟨_,hsm,hm⟩ := mem_configurations.mp hm
  have hd := joined_disjoint φ (p := p) hp
  apply conic_of_finset
  · rw [joined,Finset.card_union_of_disjoint hd]
    simpa [liftSet] using hc
  · exact joined_free φ hp hm
  · rw [joined,Finset.sum_union hd,sum_lift,sum_lift,hsp,hsm,common_neg W φ h,neg_add_cancel]

/-- The correspondence maps a conic to its two actual intersection sets.
Its inverse is the unique normalized conic through their union. -/
noncomputable def conicBlockEquiv (T : plus φ) (U : minus φ) (h : T.val = U.val) :
    MixedConics W φ T U ≃ ↥(mixedBlocks 6 T U) := by
  classical
  let f (c : MixedConics W φ T U) : ↥(mixedBlocks 6 T U) := ⟨intersections W φ c.val,c.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d hcd
    let p := (f c).val
    have eqd : (f d).val = p := (congrArg Subtype.val hcd).symm
    have through (z : MixedConics W φ T U) (hz : (f z).val = p) :
        ∀ P, meets W z.val P ↔ P ∈ joined φ p := by
      change intersections W φ z.val = p at hz
      intro P
      constructor
      · intro hh
        rcases z.property.1 P hh with h | h
        · apply Finset.mem_union_left
          apply lift_mem.mpr
          exact ⟨⟨P,h⟩,hz ▸ (intersections_plus W φ _ ⟨P,h⟩).mpr hh,rfl⟩
        · apply Finset.mem_union_right
          apply lift_mem.mpr
          exact ⟨⟨P,h⟩,hz ▸ (intersections_minus W φ _ ⟨P,h⟩).mpr hh,rfl⟩
      · intro hh
        rcases Finset.mem_union.mp hh with hh | hh
        · obtain ⟨a,ha,rfl⟩ := lift_mem.mp hh
          exact (intersections_plus W φ _ _).mp (hz.symm ▸ ha)
        · obtain ⟨b,hb,rfl⟩ := lift_mem.mp hh
          exact (intersections_minus W φ _ _).mp (hz.symm ▸ hb)
    exact Subtype.ext ((block_conic W φ h (f c).property).unique (through c rfl) (through d eqd))
  · rintro ⟨p,hp⟩
    obtain ⟨c,hc,_⟩ := block_conic W φ h hp
    obtain ⟨_,_,_,ha,hb⟩ := (Finset.mem_filter.mp hp).2
    have hf := (mem_configurations.mp ha).2.2
    have hg := (mem_configurations.mp hb).2.2
    have he : intersections W φ c = p := by
      apply Prod.ext
      · ext P
        exact ((intersections_plus W φ c _).trans (hc _)).trans (joined_plus φ hg P)
      · ext P
        exact ((intersections_minus W φ c _).trans (hc _)).trans (joined_minus φ hf P)
    refine ⟨⟨c,?_,he ▸ hp⟩,Subtype.ext he⟩
    intro P hP
    rcases Finset.mem_union.mp ((hc _).mp hP) with hh | hh
    · obtain ⟨a,_,rfl⟩ := lift_mem.mp hh
      exact Or.inl a.property
    · obtain ⟨b,_,rfl⟩ := lift_mem.mp hh
      exact Or.inr b.property

/-- Actual normalized mixed conics with a common subtotal have exactly the
`(2,4)`, `(3,3)`, and `(4,2)` product count. -/
theorem mixed_conic_count (T : plus φ) (U : minus φ) (h : T.val = U.val) :
    Nat.card (MixedConics W φ T U) =
      (configurations 2 T).card * (configurations 4 U).card +
      (configurations 3 T).card * (configurations 3 U).card +
      (configurations 4 T).card * (configurations 2 U).card := by
  have hh := common_neg W φ h
  have hT : 2 • T = 0 := Subtype.ext (by
    change 2 • T.val = 0
    rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.mpr (hh.trans (congrArg Neg.neg h.symm)))
  have hU : 2 • U = 0 := Subtype.ext (by
    change 2 • U.val = 0
    rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.mpr (h.symm.trans hh))
  rw [Nat.card_congr (conicBlockEquiv W φ T U h),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact mixed_six_count hT hU

/-- The zero-subtotal geometric count is just the product of the two
trisecant counts. -/
theorem zero_subtotal_conic_count :
    Nat.card (MixedConics W φ 0 0) = (configurations 3 (0 : plus φ)).card *
      (configurations 3 (0 : minus φ)).card := by
  rw [Nat.card_congr (conicBlockEquiv W φ 0 0 rfl),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact mixed_six_zero_count

/-- The intrinsic mixed six-point condition, before selecting either subtotal. -/
def IsMixedSix (c : Fin 5 → K) : Prop :=
  ∃ s : Finset W.Point, s.card = 6 ∧ (∀ P ∈ s, -P ∉ s) ∧
    (∀ P, meets W c P ↔ P ∈ s) ∧ (∀ P ∈ s, P ∈ plus φ ∨ P ∈ minus φ) ∧
    (∃ P ∈ s, P ∈ plus φ) ∧ (∃ P ∈ s, P ∈ minus φ)

theorem join_intersections {c : Fin 5 → K}
    (hr : ∀ P, meets W c P → P ∈ plus φ ∨ P ∈ minus φ) :
    ∀ P, meets W c P ↔ P ∈ joined φ (intersections W φ c) := by
  intro P
  constructor
  · intro hh
    rcases hr P hh with h | h
    · exact Finset.mem_union_left _ (lift_mem.mpr ⟨⟨P,h⟩,(intersections_plus W φ _ _).mpr hh,rfl⟩)
    · exact Finset.mem_union_right _ (lift_mem.mpr ⟨⟨P,h⟩,(intersections_minus W φ _ _).mpr hh,rfl⟩)
  · intro hh
    rcases Finset.mem_union.mp hh with hh | hh
    · obtain ⟨a,ha,rfl⟩ := lift_mem.mp hh
      exact (intersections_plus W φ _ _).mp ha
    · obtain ⟨b,hb,rfl⟩ := lift_mem.mp hh
      exact (intersections_minus W φ _ _).mp hb

/-- All mixed affine six-point conics have a common subtotal. It is the
unique sum of either subgroup intersection. -/
theorem mixed_iff_common_subtotal (c : Fin 5 → K) :
    IsMixedSix W φ c ↔ ∃ (T : plus φ) (U : minus φ), T.val = U.val ∧
      (∀ P, meets W c P → P ∈ plus φ ∨ P ∈ minus φ) ∧
      intersections W φ c ∈ mixedBlocks 6 T U := by
  classical
  let p := intersections W φ c
  constructor
  · rintro ⟨s,hs,hf,hc,hr,hpn,hmn⟩
    have hr' (P) (h : meets W c P) := hr P ((hc _).mp h)
    have he : joined φ p = s := by
      ext P; exact ((join_intersections W φ hr' P).symm.trans (hc P))
    have fp (a : plus φ) (ha : a ∈ p.1) : -a ∉ p.1 := by
      intro hh
      exact hf a.val ((hc _).mp ((intersections_plus W φ _ _).mp ha))
        ((hc _).mp ((intersections_plus W φ _ _).mp hh))
    have fm (b : minus φ) (hb : b ∈ p.2) : -b ∉ p.2 := by
      intro hh
      exact hf b.val ((hc _).mp ((intersections_minus W φ _ _).mp hb))
        ((hc _).mp ((intersections_minus W φ _ _).mp hh))
    let T := ∑ a ∈ p.1, a
    let U := ∑ b ∈ p.2, b
    have hz := sum_zero_of_conic W s hs hf c (fun P h => (hc P).mpr h)
    rw [←he,joined,Finset.sum_union (joined_disjoint φ fp),sum_lift,sum_lift] at hz
    change T.val + U.val = 0 at hz
    have hσ := congrArg φ hz
    rw [map_add,map_zero,(mem_plus φ).mp T.property,(mem_minus φ).mp U.property] at hσ
    refine ⟨T,U,eq_of_sub_eq_zero (by rwa [sub_eq_add_neg]),hr',Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_,?_,?_⟩⟩
    · obtain ⟨P,hP,h⟩ := hpn
      exact ⟨⟨P,h⟩,(intersections_plus W φ _ _).mpr ((hc _).mpr hP)⟩
    · obtain ⟨P,hP,h⟩ := hmn
      exact ⟨⟨P,h⟩,(intersections_minus W φ _ _).mpr ((hc _).mpr hP)⟩
    · rw [←he,joined,Finset.card_union_of_disjoint (joined_disjoint φ fp)] at hs
      simpa only [liftSet,Finset.card_map] using hs
    · exact mem_configurations.mpr ⟨rfl,rfl,fp⟩
    · exact mem_configurations.mpr ⟨rfl,rfl,fm⟩
  · rintro ⟨T,U,_,hr,h⟩
    obtain ⟨hp,hm,hc,hcp,hcm⟩ := (Finset.mem_filter.mp h).2
    have fp := (mem_configurations.mp hcp).2.2
    have fm := (mem_configurations.mp hcm).2.2
    have he := join_intersections W φ hr
    refine ⟨joined φ p,?_,joined_free φ fp fm,he,fun P hh => hr P ((he _).mpr hh),?_,?_⟩
    · rw [joined,Finset.card_union_of_disjoint (joined_disjoint φ fp)]
      simpa only [liftSet,Finset.card_map] using hc
    · obtain ⟨a,ha⟩ := hp
      exact ⟨a.val,Finset.mem_union_left _ (lift_mem.mpr ⟨a,ha,rfl⟩),a.property⟩
    · obtain ⟨b,hb⟩ := hm
      exact ⟨b.val,Finset.mem_union_right _ (lift_mem.mpr ⟨b,hb,rfl⟩),b.property⟩

/-- The intrinsic geometric set is the disjoint union of the counted blocks
over the common two-torsion group. -/
noncomputable def allConicsEquiv :
    {c : Fin 5 → K // IsMixedSix W φ c} ≃
      Σ T : ↥(plus φ ⊓ minus φ), ↥(mixedBlocks 6
        (⟨T.val,T.property.1⟩ : plus φ) (⟨T.val,T.property.2⟩ : minus φ)) := by
  classical
  let S := ↥(plus φ ⊓ minus φ)
  let t (T : S) : plus φ := ⟨T.val,T.property.1⟩
  let u (T : S) : minus φ := ⟨T.val,T.property.2⟩
  let g (z : Σ T : S, ↥(mixedBlocks 6 (t T) (u T))) :=
    (conicBlockEquiv W φ (t z.1) (u z.1) rfl).symm z.2
  let f (z : Σ T : S, ↥(mixedBlocks 6 (t T) (u T))) : {c // IsMixedSix W φ c} :=
    ⟨(g z).val,(mixed_iff_common_subtotal W φ _).mpr ⟨_,_,rfl,(g z).property⟩⟩
  symm
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨T,p⟩ ⟨U,q⟩ he
    have hc := congrArg Subtype.val he
    change (g ⟨T,p⟩).val = (g ⟨U,q⟩).val at hc
    have e : T = U := by
      have ht := (mem_configurations.mp (Finset.mem_filter.mp (g ⟨T,p⟩).property.2).2.2.2.2.1).2.1
      have hu := (mem_configurations.mp (Finset.mem_filter.mp (g ⟨U,q⟩).property.2).2.2.2.2.1).2.1
      rw [hc] at ht
      exact Subtype.ext (congrArg (fun z : plus φ => z.val) (ht.symm.trans hu))
    subst U
    have eqp := (conicBlockEquiv W φ (t T) (u T) rfl).symm.injective (Subtype.ext hc)
    exact congrArg (Sigma.mk T) eqp
  · rintro ⟨c,hc⟩
    obtain ⟨T,U,he,hr,hp⟩ := (mixed_iff_common_subtotal W φ c).mp hc
    let d : S := ⟨T.val,T.property,he.symm ▸ U.property⟩
    have hu : u d = U := Subtype.ext he
    let z : MixedConics W φ (t d) (u d) := ⟨c,hr,hu.symm ▸ hp⟩
    exact ⟨⟨d,(conicBlockEquiv W φ (t d) (u d) rfl) z⟩,Subtype.ext
      (congrArg (fun w : MixedConics W φ (t d) (u d) => w.val)
        ((conicBlockEquiv W φ (t d) (u d) rfl).symm_apply_apply z))⟩

/-- The total number of actual mixed normalized conics is the sum of the
three size products over the common rational two-torsion group. -/
theorem geometric_total [Fintype ↥(plus φ ⊓ minus φ)] :
    Nat.card {c : Fin 5 → K // IsMixedSix W φ c} =
      ∑ D : ↥(plus φ ⊓ minus φ),
        let T : plus φ := ⟨D.val,D.property.1⟩
        let U : minus φ := ⟨D.val,D.property.2⟩
        (configurations 2 T).card * (configurations 4 U).card +
        (configurations 3 T).card * (configurations 3 U).card +
        (configurations 4 T).card * (configurations 2 U).card := by
  rw [Nat.card_congr (allConicsEquiv W φ),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro D _
  let T : plus φ := ⟨D.val,D.property.1⟩
  let U : minus φ := ⟨D.val,D.property.2⟩
  exact (Nat.card_congr (conicBlockEquiv W φ T U rfl)).symm.trans (mixed_conic_count W φ T U rfl)

end Pairing

section Frobenius
variable {F L : Type*} [Field F] [Fintype F] [Field L] [DecidableEq L]
  [Algebra F L] (W : WeierstrassCurve.Affine F)

noncomputable abbrev frob : (W⁄L).Point →+ (W⁄L).Point := Point.map (FiniteField.frobeniusAlgHom F L)

/-- The union of the two subgroups consists precisely of points whose
abscissa is in the ground field. -/
theorem rational_abscissa {x y : L} (h : (W⁄L).Nonsingular x y) :
    Point.some x y h ∈ plus (frob W) ∨ Point.some x y h ∈ minus (frob W) ↔
      x ∈ Set.range (algebraMap F L) := by
  rw [mem_plus,mem_minus,frob,Point.map_some,←Point.X_eq_iff]
  constructor
  · exact Results.frobenius_fixed_in_base
  · rintro ⟨z,rfl⟩
    exact (FiniteField.frobeniusAlgHom F L).commutes z

/-- Above a ground-field abscissa, the fixed subgroup is detected by
rationality of the ordinate. -/
theorem rational_ordinate (x : F) (y : L) (h : (W⁄L).Nonsingular (algebraMap F L x) y) :
    Point.some _ _ h ∈ plus (frob W) ↔ y ∈ Set.range (algebraMap F L) := by
  rw [mem_plus]
  constructor
  · intro he; exact Results.frobenius_fixed_in_base (Point.some.inj he).2
  · rintro ⟨z,rfl⟩
    exact (Point.some.injEq ..).mpr ⟨(FiniteField.frobeniusAlgHom F L).commutes _,
      (FiniteField.frobeniusAlgHom F L).commutes _⟩

/-- On the odd-characteristic model with zero linear ordinate coefficients,
the second subgroup has ordinates `α v` with `v` in the ground field
whenever Frobenius negates the nonzero twist coordinate `α`. -/
theorem twist_ordinate (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {α : L} (hα : α ≠ 0)
    (hσ : FiniteField.frobeniusAlgHom F L α = -α)
    (x : F) (y : L) (h : (W⁄L).Nonsingular (algebraMap F L x) y) :
    Point.some _ _ h ∈ minus (frob W) ↔ ∃ v : F, y = α * algebraMap F L v := by
  let σ := FiniteField.frobeniusAlgHom F L
  have hn : (W⁄L).negY (algebraMap F L x) y = -y := by
    simp [WeierstrassCurve.Affine.negY,WeierstrassCurve.baseChange,h₁,h₃]
  rw [mem_minus,Point.neg_some]
  constructor
  · intro he
    have hy : σ y = -y := (Point.some.inj he).2.trans hn
    have hh : σ (y/α) = y/α := by rw [map_div₀,hy,show σ α = -α from hσ,neg_div_neg_eq]
    obtain ⟨v,hv⟩ := Results.frobenius_fixed_in_base hh
    exact ⟨v,by rw [hv]; field_simp⟩
  · rintro ⟨v,rfl⟩
    apply (Point.some.injEq ..).mpr
    refine ⟨σ.commutes _,?_⟩
    change σ (α * algebraMap F L v) = _
    rw [map_mul,σ.commutes,show σ α = -α from hσ,hn,neg_mul]

/-- The fixed subgroup is isomorphic, with its elliptic group law, to the
actual group of ground-field points. -/
noncomputable def plusEquiv [DecidableEq F] : (W⁄F).Point ≃+ plus (frob (L := L) W) := by
  let j := Algebra.ofId F L
  let lift := Point.map (W' := W) j
  have hf (P : (W⁄F).Point) : lift P ∈ plus (frob W) := by
    cases P with
    | zero => exact (plus _).zero_mem
    | some x y h => exact (rational_ordinate W x _ _).mpr ⟨y,rfl⟩
  let f := lift.codRestrict _ hf
  apply AddEquiv.ofBijective f
  constructor
  · intro P Q h; exact Point.map_injective (W' := W) j (congrArg Subtype.val h)
  · rintro ⟨P,hP⟩
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      have he := (mem_plus _).mp hP
      obtain ⟨hx,hy⟩ := Point.some.inj he
      obtain ⟨x₀,rfl⟩ := Results.frobenius_fixed_in_base hx
      obtain ⟨y₀,rfl⟩ := Results.frobenius_fixed_in_base hy
      exact ⟨Point.some x₀ y₀ ((W.baseChange_nonsingular j.injective ..).mp h),rfl⟩

omit [DecidableEq L] in
/-- In a quadratic finite-field extension one can choose a nonzero
Frobenius-negated coordinate. Its square is a ground-field nonsquare
in odd characteristic. -/
theorem quadratic_twist_coordinate [Fintype L] (hL : Fintype.card L = (Fintype.card F)^2)
    (h₂ : (2 : L) ≠ 0) : ∃ (δ : F) (α : L), ¬ IsSquare δ ∧ α ≠ 0 ∧
      α^2 = algebraMap F L δ ∧ FiniteField.frobeniusAlgHom F L α = -α := by
  classical
  let σ := FiniteField.frobeniusAlgHom F L
  have hex : ∃ z : L, z ∉ Set.range (algebraMap F L) := by
    by_contra! h
    have hh := Fintype.card_le_of_surjective (algebraMap F L) (fun z => h z)
    rw [hL] at hh
    have := Fintype.one_lt_card (α := F)
    nlinarith
  obtain ⟨z,hz⟩ := hex
  have hh : σ (σ z) = z := by
    change (z^Fintype.card F)^Fintype.card F = z
    rw [←pow_mul,←pow_two,←hL,FiniteField.pow_card]
  let α := z - σ z
  have hn : α ≠ 0 := fun h => hz (Results.frobenius_fixed_in_base (sub_eq_zero.mp h).symm)
  have he : σ α = -α := by simp [α,map_sub,hh]
  obtain ⟨δ,hδ⟩ := Results.frobenius_fixed_in_base
    (show σ (α^2) = α^2 by rw [map_pow,he,neg_sq])
  refine ⟨δ,α,?_,hn,hδ.symm,he⟩
  rintro ⟨v,hv⟩
  have hs : α^2 = (algebraMap F L v)^2 := by rw [←hδ,hv,map_mul,pow_two]
  have hfix : σ α = α := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · rw [h,σ.commutes]
    · rw [h,map_neg,σ.commutes]
  apply mul_ne_zero h₂ hn
  linear_combination he - hfix

omit [Fintype F] [DecidableEq L] in
/-- The affine equation on the antirational chart is exactly the quadratic
twist equation in the ground-field coordinates `x,v`. -/
theorem twist_equation (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {α : L} {δ : F}
    (hα : α^2 = algebraMap F L δ) (x v : F) :
    (W⁄L).Equation (algebraMap F L x) (α * algebraMap F L v) ↔
      δ*v^2 = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ := by
  rw [←(algebraMap F L).injective.eq_iff]
  simp [equation_iff,WeierstrassCurve.baseChange,h₁,h₃,mul_pow,hα]

/-- Reducibility of the coefficient tuple counted in a given Frobenius
subtotal fiber is equivalent to that subtotal being zero. -/
theorem fiber_splits_iff [Fintype (plus (frob (L := L) W))] [Fintype (minus (frob (L := L) W))]
    (T : plus (frob (L := L) W)) (U : minus (frob (L := L) W)) (h : T.val = U.val)
    (c : MixedConics (W⁄L) (frob W) T U) :
    Results.conicSplitsIntoLines (c.val 3) (c.val 4) (c.val 0) (c.val 1) (c.val 2) ↔ T = 0 := by
  classical
  let φ := frob (L := L) W
  let σ := FiniteField.frobeniusAlgHom F L
  let p := intersections (W⁄L) φ c.val
  obtain ⟨s,hs,hf,hi,hr,hpos,hneg⟩ :=
    (mixed_iff_common_subtotal (W⁄L) φ c.val).mpr ⟨T,U,h,c.property⟩
  obtain ⟨z,y,hy,hz,_,he⟩ := enumerate (W⁄L) s hs hf
  let P (i : Fin 6) := Point.some _ _ (hy i)
  have hm (i) : P i ∈ s := (he _).mpr ⟨i,rfl⟩
  have hbase (i) := (rational_abscissa W (hy i)).mp (hr _ (hm i))
  choose x hx using hbase
  have hxx : Function.Injective x := fun i j he => hz ((hx i).symm.trans ((congrArg _ he).trans (hx j)))
  have hy' (i) : (W⁄L).Nonsingular (algebraMap F L (x i)) (y i) := (hx i).symm ▸ hy i
  have pt (i) : Point.some _ _ (hy' i) = P i := (Point.some.injEq ..).mpr ⟨hx i,rfl⟩
  have reg (i) : y i ≠ (W⁄L).negY (algebraMap F L (x i)) (y i) := by
    intro ht
    have hh : Point.some _ _ (hy' i) = -Point.some _ _ (hy' i) := (Point.some.injEq ..).mpr ⟨rfl,ht⟩
    rw [pt] at hh
    exact hf _ (hm i) (hh ▸ hm i)
  have fixed (i) : P i ∈ plus φ ↔ y i ∈ Set.range (algebraMap F L) := by
    rw [←pt]; exact rational_ordinate W _ _ _
  have fh (i) : y i ∈ Set.range (algebraMap F L) ↔ σ (y i) = y i := by
    constructor
    · rintro ⟨v,hv⟩; rw [←hv,σ.commutes]
    · exact Results.frobenius_fixed_in_base
  have ha : ∃ i, y i ∈ Set.range (algebraMap F L) := by
    obtain ⟨Q,hQ,hp⟩ := hpos
    obtain ⟨i,rfl⟩ := (he _).mp hQ
    exact ⟨i,(fixed i).mp hp⟩
  have hb : ∃ i, y i ∉ Set.range (algebraMap F L) := by
    obtain ⟨Q,hQ,hm⟩ := hneg
    obtain ⟨i,rfl⟩ := (he _).mp hQ
    refine ⟨i,fun hh => hf _ hQ ?_⟩
    have heq : -(P i) = P i := ((mem_minus φ).mp hm).symm.trans ((mem_plus φ).mp ((fixed i).mpr hh))
    change -P i ∈ s
    rw [heq]
    exact hQ
  have hin (i) : Incident c.val (algebraMap F L (x i)) (y i) := (hx i).symm ▸ (hi _).mpr (hm i)
  have hres := Results.mixed_six_conic_factor_iff_subtotal_zero W x y hxx hy' reg ha hb
    (c.val 3) (c.val 4) (c.val 0) (c.val 1) (c.val 2) hin
  let a := Finset.univ.filter fun i => σ (y i) = y i
  have ha' (i) : i ∈ a ↔ P i ∈ plus φ := by
    simp only [a,Finset.mem_filter,Finset.mem_univ,true_and,fixed,fh]
  have hset : a.image P = liftSet _ p.1 := by
    ext Q
    constructor
    · intro hh
      obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hh
      exact lift_mem.mpr ⟨⟨P i,(ha' i).mp hii⟩,(intersections_plus _ _ _ _).mpr ((hi _).mpr (hm i)),rfl⟩
    · intro hh
      obtain ⟨b,hb,rfl⟩ := lift_mem.mp hh
      have hh := (hi b.val).mp ((intersections_plus _ _ _ _).mp hb)
      obtain ⟨i,hb'⟩ := (he _).mp hh
      change P i = b.val at hb'
      exact Finset.mem_image.mpr ⟨i,(ha' i).mpr (hb'.symm ▸ b.property),hb'⟩
  have hsum : ∑ i ∈ a, P i = T.val := by
    have hpi : Function.Injective P := fun i j heq => hz (Point.some.inj heq).1
    have hh := (mem_configurations.mp (Finset.mem_filter.mp c.property.2).2.2.2.2.1).2.1
    rw [← Finset.sum_image (f := fun Q : (W⁄L).Point => Q) hpi.injOn,hset,sum_lift,hh]
  change _ ↔ ∑ i ∈ a, (Point.some _ _ (hy' i)) = 0 at hres
  simp only [pt,hsum] at hres
  exact hres.trans ⟨fun h => Subtype.ext h,fun h => h ▸ rfl⟩

/-- The coefficient tuples of all reducible mixed conics are precisely the
zero-subtotal fiber. -/
noncomputable def splitConicEquiv [Fintype (plus (frob (L := L) W))] [Fintype (minus (frob (L := L) W))] :
    {c : Fin 5 → L // IsMixedSix (W⁄L) (frob W) c ∧
      Results.conicSplitsIntoLines (c 3) (c 4) (c 0) (c 1) (c 2)} ≃
      MixedConics (W⁄L) (frob W) 0 0 := by
  apply Equiv.subtypeEquivRight
  intro c
  constructor
  · rintro ⟨hc,hs⟩
    obtain ⟨T,U,h,hr,hp⟩ := (mixed_iff_common_subtotal _ _ c).mp hc
    have hh := (fiber_splits_iff W T U h ⟨c,hr,hp⟩).mp hs
    subst T
    have hh : U = 0 := Subtype.ext h.symm
    subst U
    exact ⟨hr,hp⟩
  · intro hc
    exact ⟨(mixed_iff_common_subtotal _ _ c).mpr ⟨0,0,rfl,hc⟩,
      (fiber_splits_iff W 0 0 rfl ⟨c,hc⟩).mpr rfl⟩

open Polynomial

private theorem finite_two_step_subgroup (H : AddSubgroup (W⁄L).Point)
    (hh : ∀ P ∈ H, frob W (frob W P) = P) : Finite H := by
  classical
  let q := Fintype.card F
  let f : L[X] := X^(q^2) - X
  have hn : f ≠ 0 := X_pow_sub_X_ne_zero (by have := Fintype.one_lt_card (α := F); dsimp [q]; nlinarith)
  let r := f.roots.toFinset
  let σ := FiniteField.frobeniusAlgHom F L
  have hroot {v : L} (h : σ (σ v) = v) : v ∈ r := by
    apply Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_)
    change (v^q)^q = v at h
    simpa [f,Polynomial.IsRoot,FiniteField.coe_frobeniusAlgHom,pow_mul,pow_two] using sub_eq_zero.mpr h
  let enc : (W⁄L).Point → Option (L × L)
    | .zero => none
    | .some x y _ => some (x,y)
  have he : Function.Injective enc := by rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he <;> simp_all [enc]
  let bound := insert none ((r ×ˢ r).image some)
  have hb (P : H) : enc P.val ∈ bound := by
    obtain ⟨P,hP⟩ := P
    cases P with
    | zero => exact Finset.mem_insert_self _ _
    | some x y h =>
      have hxy := Point.some.inj (hh _ hP)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(x,y),Finset.mem_product.mpr ⟨hroot hxy.1,hroot hxy.2⟩,rfl⟩)
  exact Finite.of_injective (fun P : H => (⟨enc P.val,hb P⟩ : ↥bound))
    (fun P Q h => Subtype.ext (he (congrArg Subtype.val h)))

private noncomputable instance plusFintype : Fintype (plus (frob (L := L) W)) := by
  have := finite_two_step_subgroup (L := L) W (plus (frob W)) (fun P h => by rw [(mem_plus _).mp h,(mem_plus _).mp h])
  exact Fintype.ofFinite _
private noncomputable instance minusFintype : Fintype (minus (frob (L := L) W)) := by
  have := finite_two_step_subgroup (L := L) W (minus (frob W)) (fun P h => by rw [(mem_minus _).mp h,map_neg,(mem_minus _).mp h,neg_neg])
  exact Fintype.ofFinite _
private noncomputable instance commonFintype :
    Fintype ↥(plus (frob (L := L) W) ⊓ minus (frob W)) := by
  have := finite_two_step_subgroup (L := L) W (plus (frob W) ⊓ minus (frob W)) (fun P h => by rw [(mem_plus _).mp h.1,(mem_plus _).mp h.1])
  exact Fintype.ofFinite _

/-- The geometric count over an arbitrary ordinate extension, specialized to
Frobenius. In a quadratic extension this enumerates the base and twist
blocks above all nonbranch rational abscissae. -/
theorem frobenius_geometric_total :
    Nat.card {c : Fin 5 → L // IsMixedSix (W⁄L) (frob W) c} =
      ∑ D : ↥(plus (frob (L := L) W) ⊓ minus (frob W)),
        let T : plus (frob W) := ⟨D.val,D.property.1⟩
        let U : minus (frob W) := ⟨D.val,D.property.2⟩
        (configurations 2 T).card * (configurations 4 U).card +
        (configurations 3 T).card * (configurations 3 U).card +
        (configurations 4 T).card * (configurations 2 U).card :=
  geometric_total (W⁄L) (frob W)

/-- The number of reducible mixed conics is the product of the actual
zero-sum triple counts on the curve and twist. -/
theorem reducible_mixed_count :
    Nat.card {c : Fin 5 → L // IsMixedSix (W⁄L) (frob W) c ∧
      Results.conicSplitsIntoLines (c 3) (c 4) (c 0) (c 1) (c 2)} =
      (configurations 3 (0 : plus (frob (L := L) W))).card *
      (configurations 3 (0 : minus (frob (L := L) W))).card :=
  (Nat.card_congr (splitConicEquiv W)).trans (zero_subtotal_conic_count _ _)

open Polynomial

/-- Bivariate polynomial of a normalized conic coefficient tuple. -/
noncomputable def conicPolynomial (c : Fin 5 → L) : Polynomial (Polynomial L) :=
  X^2 + C (C (c 3)*X+C (c 4))*X + C (C (c 0)*X^2+C (c 1)*X+C (c 2))

/-- The irreducible mixed conic count is exactly the sum over the nonzero
common two-torsion subtotals. -/
theorem irreducible_mixed_count :
    Nat.card {c : Fin 5 → L // IsMixedSix (W⁄L) (frob W) c ∧ Irreducible (conicPolynomial c)} =
      ∑ D ∈ (Finset.univ : Finset ↥(plus (frob (L := L) W) ⊓ minus (frob W))).erase 0,
        let T : plus (frob W) := ⟨D.val,D.property.1⟩
        let U : minus (frob W) := ⟨D.val,D.property.2⟩
        (configurations 2 T).card * (configurations 4 U).card +
        (configurations 3 T).card * (configurations 3 U).card +
        (configurations 4 T).card * (configurations 2 U).card := by
  classical
  let mix := IsMixedSix (W⁄L) (frob (L := L) W)
  let split (c : Fin 5 → L) := Results.conicSplitsIntoLines (c 3) (c 4) (c 0) (c 1) (c 2)
  let irr (c : Fin 5 → L) := Irreducible (conicPolynomial c)
  have he (c : Fin 5 → L) : ¬split c ↔ irr c := by
    simpa only [not_not,split,irr,conicPolynomial] using (not_congr (Results.conic_not_irreducible_iff_splits
      (c 3) (c 4) (c 0) (c 1) (c 2))).symm
  let e := (Equiv.sumCompl (fun c : Subtype mix => split c.val)).symm.trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter mix split).sumCongr
      ((Equiv.subtypeSubtypeEquivSubtypeInter mix (fun c => ¬split c)).trans
        (Equiv.subtypeEquivRight fun c => and_congr_right (fun _ => he c)))
  have : Finite (Subtype mix) := Finite.of_equiv _ (allConicsEquiv (W⁄L) (frob W)).symm
  have finitePart (p : (Fin 5 → L) → Prop) : Finite {c // mix c ∧ p c} :=
    Finite.of_injective (fun c : {c // mix c ∧ p c} => (⟨c.val,c.property.1⟩ : Subtype mix))
      (fun a b h => Subtype.ext (congrArg (fun c : Subtype mix => c.val) h))
  let := finitePart split
  let := finitePart irr
  have hcard := Nat.card_congr e
  rw [Nat.card_sum] at hcard
  let term (D : ↥(plus (frob (L := L) W) ⊓ minus (frob W))) :=
    let T : plus (frob W) := ⟨D.val,D.property.1⟩
    let U : minus (frob W) := ⟨D.val,D.property.2⟩
    (configurations 2 T).card * (configurations 4 U).card +
      (configurations 3 T).card * (configurations 3 U).card +
      (configurations 4 T).card * (configurations 2 U).card
  have ht := frobenius_geometric_total (L := L) W
  change Nat.card (Subtype mix) = ∑ D, term D at ht
  have hr := reducible_mixed_count (L := L) W
  have hz : term 0 = (configurations 3 (0 : plus (frob (L := L) W))).card *
      (configurations 3 (0 : minus (frob (L := L) W))).card := by
    change (configurations 2 (0 : plus _)).card * _ + _ + _ * (configurations 2 (0 : minus _)).card = _
    simp [configurations_two_zero_empty]
    rfl
  change Nat.card {c // mix c ∧ split c} = _ at hr
  rw [←hz] at hr
  change Nat.card {c // mix c ∧ irr c} = ∑ D ∈ Finset.univ.erase 0, term D
  have hsum := Finset.sum_erase_add Finset.univ term (Finset.mem_univ 0)
  omega

end Frobenius

end TraceCriterion.FrobeniusSections
