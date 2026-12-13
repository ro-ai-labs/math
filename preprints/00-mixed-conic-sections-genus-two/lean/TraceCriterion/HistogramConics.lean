import TraceCriterion.HistogramSupports
import TraceCriterion.FrobeniusSections
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The multiplicity histogram for normalized conic coefficients -/

open WeierstrassCurve.Affine Finset
open scoped BigOperators

namespace TraceCriterion.SupportHistogram

open SectionCounts FrobeniusSections

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
  (φ : W.Point →+ W.Point) [Fintype (plus φ)] [Fintype (minus φ)]
local notation "A" => Abscissa (plus φ)
local notation "B" => Abscissa (minus φ)

/-- A normalized conic has this unsigned support if its entire affine intersection
is in the two subgroups, uses each sign pair at most once, and projects onto
these prescribed sets of sign pairs. -/
def ConicsAt (s : Finset A) (t : Finset B) :=
  {c : Fin 5 → K //
    (∀ P, meets W c P → P ∈ plus φ ∨ P ∈ minus φ) ∧
    let p := intersections W φ c
    (∀ P ∈ p.1, -P ∉ p.1) ∧ (∀ Q ∈ p.2, -Q ∉ p.2) ∧
      signedSupport p.1 = s ∧ signedSupport p.2 = t}

private def blockFiber {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : Finset (Abscissa G)) := (configurations s.card (0:G)).filter (fun k => signedSupport k = s)

private lemma signed_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : Finset G} (hp : ∀ x ∈ p, -x ∉ p) : (signedSupport p).card = p.card :=
  card_support (mem_configurations.mpr ⟨rfl,rfl,hp⟩ : p ∈ configurations p.card (∑ x ∈ p, x))

omit [Fintype (plus φ)] [Fintype (minus φ)] in
private theorem separate_sum (ho : ∀ x : plus φ, x = -x → x=0)
    (x : plus φ) (y : minus φ) (hz : x.val+y.val=0) : x=0 ∧ y=0 := by
  have hh := congrArg φ hz
  rw [map_add,map_zero,(mem_plus _).mp x.property,(mem_minus _).mp y.property] at hh
  have hxy : x.val = y.val := eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  have hx := ho x (Subtype.ext ((eq_neg_of_add_eq_zero_left hz).trans (congrArg Neg.neg hxy.symm)))
  exact ⟨hx,Subtype.ext (hxy.symm.trans (congrArg (fun w : plus φ => w.val) hx))⟩

omit [Fintype (plus φ)] [Fintype (minus φ)] in
private theorem minus_odd (ho : ∀ x : plus φ, x = -x → x=0) (y : minus φ) (hy : y= -y) : y=0 := by
  have hneg : y.val = -y.val := congrArg Subtype.val hy
  let x : plus φ := ⟨y.val,(mem_plus φ).mpr (((mem_minus φ).mp y.property).trans hneg.symm)⟩
  exact Subtype.ext (congrArg (fun w : plus φ => w.val) (ho x (Subtype.ext hneg)))

/-- The normalized coefficient fiber and the two independent group signing
fibers have the same size, including for single-type supports. -/
theorem conicsAt_card (ho : ∀ x : plus φ, x = -x → x=0) (s : Finset A) (t : Finset B)
    (hs : s.card+t.card=6) :
    Nat.card (ConicsAt W φ s t) = (signings s).card*(signings t).card := by
  classical
  let F := blockFiber s ×ˢ blockFiber t
  have hblock (c : ConicsAt W φ s t) : intersections W φ c.val ∈ F := by
    let p := intersections W φ c.val
    obtain ⟨hr,ha,hb,hsa,hsb⟩ := c.property
    have hc₁ : p.1.card = s.card := (signed_card ha).symm.trans (congrArg Finset.card hsa)
    have hc₂ : p.2.card = t.card := (signed_card hb).symm.trans (congrArg Finset.card hsb)
    have hd := joined_disjoint φ (p := p) ha
    have hc : (joined φ p).card=6 := by
      rw [joined,card_union_of_disjoint hd]; simpa [liftSet,hc₁,hc₂] using hs
    have hz := sum_zero_of_conic W (joined φ p) hc (joined_free φ ha hb) c.val
      (fun P hP => (join_intersections W φ hr P).mpr hP)
    rw [joined,sum_union hd,sum_lift,sum_lift] at hz
    obtain ⟨hz₁,hz₂⟩ := separate_sum W φ ho _ _ hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_configurations.mpr ⟨hc₁,hz₁,ha⟩,hsa⟩,
      mem_filter.mpr ⟨mem_configurations.mpr ⟨hc₂,hz₂,hb⟩,hsb⟩⟩
  let f (c : ConicsAt W φ s t) : ↥F := ⟨intersections W φ c.val,hblock c⟩
  have ex (p : Finset (plus φ) × Finset (minus φ)) (hp : p ∈ F) :
      ∃! c, ∀ P, meets W c P ↔ P ∈ joined φ p := by
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨hc₁,hz₁,h₁⟩ := mem_configurations.mp (mem_filter.mp hl).1
    obtain ⟨hc₂,hz₂,h₂⟩ := mem_configurations.mp (mem_filter.mp hr).1
    have hd := joined_disjoint φ (p := p) h₁
    apply conic_of_finset
    · rw [joined,card_union_of_disjoint hd]
      simpa only [liftSet,card_map,hc₁,hc₂] using hs
    · exact joined_free φ h₁ h₂
    · rw [joined,sum_union hd,sum_lift,sum_lift,hz₁,hz₂]
      rfl
  have bij : Function.Bijective f := by
    constructor
    · intro c d h
      have hh := congrArg Subtype.val h
      change intersections W φ c.val = intersections W φ d.val at hh
      apply Subtype.ext
      apply (ex _ (hblock d)).unique _ (join_intersections W φ d.property.1)
      rw [←hh]; exact join_intersections W φ c.property.1
    · rintro ⟨p,hp⟩
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      have fp := (mem_configurations.mp (mem_filter.mp hl).1).2.2
      have fm := (mem_configurations.mp (mem_filter.mp hr).1).2.2
      obtain ⟨c,hc,_⟩ := ex p hp
      have he : intersections W φ c = p := by
        apply Prod.ext
        · ext P; exact ((intersections_plus W φ c _).trans (hc _)).trans (joined_plus φ fm P)
        · ext P; exact ((intersections_minus W φ c _).trans (hc _)).trans (joined_minus φ fp P)
      refine ⟨⟨c,?_,?_⟩,Subtype.ext he⟩
      · intro P hP
        rcases mem_union.mp ((hc P).mp hP) with h | h
        · obtain ⟨a,_,rfl⟩ := lift_mem.mp h
          exact Or.inl a.property
        · obtain ⟨b,_,rfl⟩ := lift_mem.mp h
          exact Or.inr b.property
      · dsimp only; rw [he]; exact ⟨fp,fm,(mem_filter.mp hl).2,(mem_filter.mp hr).2⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_coe,
    signing_fiber ho,signing_fiber (minus_odd W φ ho)]
  exact card_product _ _

/-- Count six-abscissa supports by the number of actual coefficient tuples. -/
noncomputable def geometricHistogram (k : ℕ) : Finset (Finset A × Finset B) := by
  classical exact univ.filter fun p => p.1.card+p.2.card=6 ∧ Nat.card (ConicsAt W φ p.1 p.2) = k

theorem geometricHistogram_eq (ho : ∀ x : plus φ, x = -x → x=0) (k : ℕ) :
    geometricHistogram W φ k = histogramSupports (plus φ) (minus φ) k := by
  classical
  ext ⟨s,t⟩
  simp only [geometricHistogram,histogramSupports,mem_filter,mem_univ,true_and]
  exact and_congr_right (fun hs => by rw [conicsAt_card W φ ho s t hs])

theorem four_conic_histogram (ho : ∀ x : plus φ, x = -x → x=0) :
    (geometricHistogram W φ 4).card =
      (disjointPairs univ (unsignedTriples (plus φ))).card +
      (disjointPairs univ (unsignedTriples (minus φ))).card +
      (unsignedTriples (plus φ)).card*(unsignedTriples (minus φ)).card := by
  rw [geometricHistogram_eq W φ ho]
  exact four_support_histogram ho (minus_odd W φ ho)

theorem two_conic_histogram (ho : ∀ x : plus φ, x = -x → x=0) :
    2*(geometricHistogram W φ 2).card + 4*((disjointPairs univ (unsignedTriples (plus φ))).card +
      (disjointPairs univ (unsignedTriples (minus φ))).card) =
      (configurations 6 (0:plus φ)).card+(configurations 6 (0:minus φ)).card := by
  rw [geometricHistogram_eq W φ ho]
  exact two_support_histogram ho (minus_odd W φ ho)

section Coordinates

variable {F L : Type*} [Field F] [Fintype F] [DecidableEq F] [Field L] [DecidableEq L]
  [Algebra F L] (E : WeierstrassCurve.Affine F)
local notation "φ₀" => frob (L := L) E
local notation "A₀" => Abscissa (plus φ₀)
local notation "B₀" => Abscissa (minus φ₀)

def pointX {K : Type*} [Field K] {V : WeierstrassCurve.Affine K} : V.Point → K
  | .zero => 0
  | .some x _ _ => x

private lemma pointX_eq {K : Type*} [Field K] {V : WeierstrassCurve.Affine K} {P Q : V.Point}
    (hp : P ≠ 0) (hq : Q ≠ 0) : pointX P = pointX Q ↔ P=Q ∨ P= -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ _ =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some _ _ _ => exact Point.X_eq_iff

private noncomputable def rep {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a : Abscissa G) : G :=
  (represents a).choose

private lemma rep_ne {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a : Abscissa G) : rep a ≠ 0 :=
  (represents a).choose_spec.choose

private lemma rep_sign {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a : Abscissa G) :
    signs (rep a) = a.val := congrArg Subtype.val (represents a).choose_spec.choose_spec

omit [Fintype F] [DecidableEq F] in
private lemma rep_val_ne (H : AddSubgroup (E⁄L).Point) [Fintype H] (a : Abscissa H) : (rep a).val ≠ 0 :=
  fun h => rep_ne a (Subtype.ext h)

noncomputable def xLabel : A₀ ⊕ B₀ → L :=
  Sum.elim (fun a => pointX (rep a).val) (fun b => pointX (rep b).val)

omit [Fintype F] [DecidableEq F] in
private theorem pure_label (H : AddSubgroup (E⁄L).Point) [Fintype H] {a b : Abscissa H}
    (h : pointX (rep a).val = pointX (rep b).val) : a=b := by
  apply Subtype.ext
  rw [←rep_sign a,←rep_sign b,signs_eq_iff]
  rcases (pointX_eq (rep_val_ne E H a) (rep_val_ne E H b)).mp h with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

omit [DecidableEq F] in
private theorem no_cross_x (ho : ∀ x : plus φ₀, x= -x → x=0) (a : A₀) (b : B₀) :
    pointX (rep a).val ≠ pointX (rep b).val := by
  intro he
  have hh := (pointX_eq (rep_val_ne E _ a) (rep_val_ne E _ b)).mp he
  have hm : (rep a).val ∈ minus φ₀ := hh.elim (fun h => h.symm ▸ (rep b).property)
    (fun h => h.symm ▸ (minus φ₀).neg_mem (rep b).property)
  exact rep_ne a (ho _ (Subtype.ext (((mem_plus φ₀).mp (rep a).property).symm.trans ((mem_minus φ₀).mp hm))))

omit [DecidableEq F] in
private theorem label_injective (ho : ∀ x : plus φ₀, x= -x → x=0) : Function.Injective (xLabel (L := L) E) := by
  rintro (a | a) (b | b) he
  · exact congrArg Sum.inl (pure_label E _ he)
  · exact (no_cross_x E ho a b he).elim
  · exact (no_cross_x E ho b a he.symm).elim
  · exact congrArg Sum.inr (pure_label E _ he)

omit [DecidableEq F] in
private theorem label_base (a : A₀ ⊕ B₀) : xLabel E a ∈ Set.range (algebraMap F L) := by
  have hh (P : (E⁄L).Point) (hp : P ≠ 0) (h : P ∈ plus φ₀ ∨ P ∈ minus φ₀) :
      pointX P ∈ Set.range (algebraMap F L) := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y hy => exact (rational_abscissa E hy).mp h
  cases a with
  | inl a => exact hh _ (rep_val_ne E _ a) (Or.inl (rep a).property)
  | inr b => exact hh _ (rep_val_ne E _ b) (Or.inr (rep b).property)

omit [Fintype F] [DecidableEq F] in
private theorem rep_x (H : AddSubgroup (E⁄L).Point) [Fintype H] (P : H) (h : P ≠ 0) :
    pointX (rep (abscissaOf P h)).val = pointX P.val := by
  apply (pointX_eq (rep_val_ne E _ _) (fun hh => h (Subtype.ext hh))).mpr
  have hh := (signs_eq_iff _ _).mp (rep_sign (abscissaOf P h))
  exact hh.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))

omit [Fintype F] [DecidableEq F] [DecidableEq L] in
private lemma ordinate_exists [IsAlgClosed L] (hΔ : E.Δ ≠ 0) (x : L) : ∃ y : L, (E⁄L).Nonsingular x y := by
  let V := E⁄L
  let d := V.a₁*x+V.a₃
  let e := x^3+V.a₂*x^2+V.a₄*x+V.a₆
  let f : Polynomial L := Polynomial.X^2+Polynomial.C d*Polynomial.X-Polynomial.C e
  have hd : f.degree=2 := by dsimp [f]; compute_degree!
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f (hd ▸ (by decide : (2 : WithBot ℕ) ≠ 0))
  have hD : V.Δ ≠ 0 := by
    change (E.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  refine ⟨y,(V.equation_iff_nonsingular_of_Δ_ne_zero hD).mp ?_⟩
  rw [V.equation_iff]
  simp only [Polynomial.IsRoot.def,f,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,d,e] at hy
  linear_combination hy

/-- The ground-field abscissa carried by each of the two kinds of sign pair. -/
noncomputable def fieldCoordinate (a : A₀ ⊕ B₀) : F := (label_base E a).choose

omit [DecidableEq F] in
theorem fieldCoordinate_spec (a : A₀ ⊕ B₀) : algebraMap F L (fieldCoordinate E a) = xLabel E a :=
  (label_base E a).choose_spec

private theorem odd_fixed_torsion (ho : Odd (Nat.card (E⁄F).Point)) (x : plus φ₀) (h : x= -x) : x=0 := by
  have hodd : Odd (Nat.card (plus φ₀)) := (Nat.card_congr (plusEquiv (L := L) E).toEquiv) ▸ ho
  apply (Nat.coprime_two_right.mpr hodd).nsmul_right_bijective.injective
  change 2 • x = 2 • (0 : plus φ₀)
  rw [nsmul_zero,two_nsmul,←eq_neg_iff_add_eq_zero]
  exact h

/-- The disjoint union of the two sign-pair sets is precisely the set of
all ground-field abscissae, including abscissa zero. -/
noncomputable def fieldAbscissaEquiv [IsAlgClosed L] (hΔ : E.Δ ≠ 0) (ho : Odd (Nat.card (E⁄F).Point)) :
    A₀ ⊕ B₀ ≃ F := by
  have ht := odd_fixed_torsion (L := L) E ho
  apply Equiv.ofBijective (fieldCoordinate E)
  constructor
  · intro i j h
    apply label_injective E ht
    rw [←fieldCoordinate_spec E i,←fieldCoordinate_spec E j,h]
  · intro x
    obtain ⟨y,hy⟩ := ordinate_exists (L := L) E hΔ (algebraMap F L x)
    let P := Point.some _ _ hy
    have hP : P ≠ 0 := Point.some_ne_zero hy
    rcases (rational_abscissa E hy).mpr ⟨x,rfl⟩ with h | h
    · let Q : plus φ₀ := ⟨P,h⟩
      have hn : Q ≠ 0 := fun he => hP (congrArg Subtype.val he)
      refine ⟨Sum.inl (abscissaOf Q hn),(algebraMap F L).injective ?_⟩
      exact (fieldCoordinate_spec E _).trans (rep_x E _ Q hn)
    · let Q : minus φ₀ := ⟨P,h⟩
      have hn : Q ≠ 0 := fun he => hP (congrArg Subtype.val he)
      refine ⟨Sum.inr (abscissaOf Q hn),(algebraMap F L).injective ?_⟩
      exact (fieldCoordinate_spec E _).trans (rep_x E _ Q hn)

/-- The histogram as actual six-element subsets of the ground field.
The map to field coordinates preserves the full signed point pairs. -/
noncomputable def fieldHistogram [IsAlgClosed L] (hΔ : E.Δ ≠ 0) (ho : Odd (Nat.card (E⁄F).Point)) (k : ℕ) :
    Finset (Finset F) :=
  (geometricHistogram (E⁄L) φ₀ k).map
    ((Finset.sumEquiv.toEquiv.symm.trans (fieldAbscissaEquiv E hΔ ho).finsetCongr).toEmbedding)

theorem fieldHistogram_card [IsAlgClosed L] (hΔ : E.Δ ≠ 0) (ho : Odd (Nat.card (E⁄F).Point)) (k : ℕ) :
    (fieldHistogram (L := L) E hΔ ho k).card = (geometricHistogram (E⁄L) φ₀ k).card :=
  card_map _

theorem field_four_histogram [IsAlgClosed L] (hΔ : E.Δ ≠ 0) (ho : Odd (Nat.card (E⁄F).Point)) :
    (fieldHistogram (L := L) E hΔ ho 4).card =
      (disjointPairs univ (unsignedTriples (plus φ₀))).card +
      (disjointPairs univ (unsignedTriples (minus φ₀))).card +
      (unsignedTriples (plus φ₀)).card*(unsignedTriples (minus φ₀)).card := by
  rw [fieldHistogram_card]
  exact four_conic_histogram _ _ (odd_fixed_torsion E ho)

theorem field_two_histogram [IsAlgClosed L] (hΔ : E.Δ ≠ 0) (ho : Odd (Nat.card (E⁄F).Point)) :
    2*(fieldHistogram (L := L) E hΔ ho 2).card +
      4*((disjointPairs univ (unsignedTriples (plus φ₀))).card+(disjointPairs univ (unsignedTriples (minus φ₀))).card) =
      (configurations 6 (0:plus φ₀)).card+(configurations 6 (0:minus φ₀)).card := by
  rw [fieldHistogram_card]
  exact two_conic_histogram _ _ (odd_fixed_torsion E ho)

theorem field_zero_two_four_total [IsAlgClosed L] (hΔ : E.Δ ≠ 0) (ho : Odd (Nat.card (E⁄F).Point)) :
    (fieldHistogram (L := L) E hΔ ho 0).card+(fieldHistogram (L := L) E hΔ ho 2).card+
      (fieldHistogram (L := L) E hΔ ho 4).card = (Fintype.card F).choose 6 := by
  have ht := odd_fixed_torsion (L := L) E ho
  simp only [fieldHistogram_card,geometricHistogram_eq _ _ ht]
  rw [zero_two_four_total ht (minus_odd _ _ ht),←Fintype.card_sum,
    Fintype.card_congr (fieldAbscissaEquiv (L := L) E hΔ ho)]

end Coordinates

end TraceCriterion.SupportHistogram
