import TraceCriterion.Secp256k1PointDivision

/-! Translated abscissae and reflection about a fixed rational point. -/
namespace TraceCriterion.Secp256k1

/-- Two points give the same translated x-coordinate exactly when they
coincide or are reflections of one another about the reference point. -/
theorem reference_x_eq_iff (S P Q : curve.Point) :
    (P-S).xRep = (Q-S).xRep ↔ P = Q ∨ P+Q = S+S := by
  rw [WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff, sub_left_inj, neg_sub,
    sub_eq_sub_iff_add_eq_add]

/-- Two distinct rational reference points distinguish every input point by
their translated x-coordinates, with the point at infinity included. -/
theorem two_reference_x_injective {S T : curve.Point} (distinct : S ≠ T) :
    Function.Injective (fun P : curve.Point => ((P-S).xRep, (P-T).xRep)) := by
  intro P Q h
  rcases (reference_x_eq_iff S P Q).mp (congrArg Prod.fst h) with hp | hs
  · exact hp
  rcases (reference_x_eq_iff T P Q).mp (congrArg Prod.snd h) with hp | ht
  · exact hp
  have he : 2 • S = 2 • T := by simpa only [two_nsmul] using hs.symm.trans ht
  have hz : 2 • (S-T) = 0 := by rw [nsmul_sub, he, sub_self]
  exact (distinct (sub_eq_zero.mp (rational_two_torsion hz))).elim

/-- On the ±G cycle, relative abscissae and unsigned distances identify
exactly the same pairs. This equivalence compares observations. -/
theorem relative_x_eq_iff_equal_distance {i j : ℕ} (hi : i < n) (hj : j < n) :
    (i • generator).xRep = (j • generator).xRep ↔ min i (n-i) = min j (n-j) := by
  have inj {a b : ℕ} (ha : a < n) (hb : b < n) (eq : a • generator = b • generator) : a = b :=
    nsmul_injOn_Iio_addOrderOf (x := generator)
      (by simpa only [Set.mem_Iio, generator_order] using ha)
      (by simpa only [Set.mem_Iio, generator_order] using hb) eq
  have negated : (n-j) • generator = -(j • generator) := by
    rw [sub_nsmul generator hj.le, generator_nsmul, zero_add]
  rw [WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff]
  constructor
  · rintro (eq | eq)
    · rw [inj hi hj eq]
    · by_cases zero : j = 0
      · subst j
        have eq' : i • generator = 0 • generator := by simpa only [zero_nsmul, neg_zero] using eq
        rw [inj hi hj eq']
      · have : i = n-j := inj hi (by omega) (eq.trans negated.symm)
        omega
  · intro eq
    by_cases same : i = j
    · exact Or.inl (same ▸ rfl)
    · have h : i = n-j := by omega
      exact Or.inr (h ▸ negated)

/-- On the odd cycle with moves ±G, from position i relative to the target,
the backward neighbor is the closer one precisely in the first half. -/
theorem backward_neighbor_closer {i : ℕ} (hpos : 0 < i) (hi : i < n) :
    min (i-1) (n-(i-1)) < min (i+1) (n-(i+1)) ↔ 2*i < n := by
  have odd : n = 2*(n/2)+1 := by decide
  omega

/-- A binary direction choice that is invariant under negating the
displacement from the target is correct on exactly half the nonzero
displacements. True means choosing the backward step. -/
theorem negation_invariant_direction_count (choice : curve.Point → Bool)
    (evenChoice : ∀ R, choice (-R) = choice R) :
    ((Finset.Icc 1 (n-1)).filter (fun i => (choice (i • generator) = true ↔ 2*i < n))).card =
      (n-1)/2 := by
  classical
  let s := Finset.Icc 1 (n-1)
  let good (i : ℕ) := choice (i • generator) = true ↔ 2*i < n
  have odd : n = 2*(n/2)+1 := by decide
  have reflected {i : ℕ} (hi : i ∈ s) : n-i ∈ s := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_Icc.mpr
    omega
  have flip {i : ℕ} (hi : i ∈ s) : good (n-i) ↔ ¬good i := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    have le : i ≤ n := by omega
    have opposite : 2*(n-i) < n ↔ ¬2*i < n := by omega
    simp only [good, sub_nsmul generator le, generator_nsmul, zero_add, evenChoice, opposite]
    tauto
  have twice {i : ℕ} (hi : i ∈ s) : n - (n-i) = i := by
    have := (Finset.mem_Icc.mp hi).2
    omega
  have equal : (s.filter good).card = (s.filter (fun i => ¬good i)).card := by
    apply Finset.card_nbij' (fun i => n-i) (fun i => n-i)
    · intro i hi
      obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨reflected hi, fun ht => (flip hi).mp ht hg⟩
    · intro i hi
      obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨reflected hi, (flip hi).mpr hg⟩
    · intro i hi
      exact twice (Finset.mem_filter.mp hi).1
    · intro i hi
      exact twice (Finset.mem_filter.mp hi).1
  have total := s.card_filter_add_card_filter_not good
  have size : s.card = n-1 := by simp [s, Nat.card_Icc]
  change (s.filter good).card = (n-1)/2
  omega

/-- A direction choice from the translated abscissa at the target is
correct on exactly half the other points, for every target S. -/
theorem one_reference_direction_count (S : curve.Point) (choose : (Fin 2 → F) → Bool) :
    ((Finset.Icc 1 (n-1)).filter (fun i =>
      (choose (S + i • generator - S).xRep = true ↔ 2*i < n))).card = (n-1)/2 := by
  have translate (i : ℕ) : S + i • generator - S = i • generator := by abel
  simpa only [translate] using negation_invariant_direction_count
    (fun R => choose R.xRep) (fun R => congrArg choose (WeierstrassCurve.Affine.Point.xRep_neg R))

/-- All translated abscissae observed from a fixed finite set of references. -/
noncomputable def referenceRecord (refs : Finset curve.Point) (P : curve.Point) :
    ↥refs → Fin 2 → F := fun S => (P-S.val).xRep

theorem reference_record_eq_iff (refs : Finset curve.Point) (P Q : curve.Point) :
    referenceRecord refs P = referenceRecord refs Q ↔ P = Q ∨ ∀ S ∈ refs, P+Q = S+S := by
  constructor
  · intro eq
    by_cases same : P = Q
    · exact Or.inl same
    · exact Or.inr (fun S hS => ((reference_x_eq_iff S P Q).mp (congrFun eq ⟨S,hS⟩)).resolve_left same)
  · rintro (rfl | h)
    · rfl
    · funext S
      exact (reference_x_eq_iff S.val P Q).mpr (Or.inr (h S.val S.property))

private theorem singleton_readings_at (S : curve.Point) {i j : ℕ} (hi : i < n) (hj : j < n) :
    referenceRecord {S} (S+i • generator) = referenceRecord {S} (S+j • generator) ↔
      min i (n-i) = min j (n-j) := by
  rw [← relative_x_eq_iff_equal_distance hi hj]
  have translate (k : ℕ) : S + k • generator - S = k • generator := by abel
  constructor
  · intro h
    simpa only [referenceRecord, translate] using congrFun h ⟨S,Finset.mem_singleton_self S⟩
  · intro h
    funext R
    have hr : R.val = S := Finset.mem_singleton.mp R.property
    simpa only [referenceRecord, hr, translate] using h

private theorem singleton_reading_count (S : curve.Point) :
    Nat.card (Set.range (referenceRecord {S})) = (n+1)/2 := by
  let sample (i : Fin ((n+1)/2)) := referenceRecord {S} (S+i.val • generator)
  have reduced (i : Fin ((n+1)/2)) : min i.val (n-i.val) = i.val := by
    have := i.isLt
    omega
  have within (i : Fin ((n+1)/2)) : i.val < n := by
    have := i.isLt
    omega
  have injective : Function.Injective sample := by
    intro i j eq
    apply Fin.ext
    simpa only [reduced] using ((singleton_readings_at S (within i) (within j)).mp eq)
  have covers : Set.range sample = Set.range (referenceRecord {S}) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · rintro _ ⟨P,rfl⟩
      obtain ⟨j,hj⟩ := generator_coefficients_bijective.surjective (P-S)
      change j.val • generator = P-S at hj
      have hp : S+j.val • generator = P := by rw [hj]; abel
      have odd : n+1 = 2*((n+1)/2) := by decide
      let i : Fin ((n+1)/2) := ⟨min j.val (n-j.val), by
        rw [min_lt_iff]
        have := j.isLt
        omega⟩
      refine ⟨i, ?_⟩
      change referenceRecord {S} (S+i.val • generator) = referenceRecord {S} P
      rw [← hp, singleton_readings_at S (within i) j.isLt, reduced]
  rw [← covers, Nat.card_range_of_injective injective, Nat.card_fin]

/-- The possible observation records number one for no reference, (n+1)/2
for one reference and n for any two or more distinct references. -/
theorem reference_record_count (refs : Finset curve.Point) :
    Nat.card (Set.range (referenceRecord refs)) =
      if refs.card = 0 then 1 else if refs.card = 1 then (n+1)/2 else n := by
  classical
  split_ifs with empty single
  · have he := Finset.card_eq_zero.mp empty
    subst refs
    have eq : Set.range (referenceRecord ∅) = {referenceRecord ∅ 0} := by
      ext r
      constructor
      · rintro ⟨P,rfl⟩
        exact Set.mem_singleton_iff.mpr ((reference_record_eq_iff _ _ _).mpr (Or.inr (by simp)))
      · rintro (rfl : r = referenceRecord ∅ 0)
        exact ⟨0,rfl⟩
    rw [eq]
    simp
  · obtain ⟨S,rfl⟩ := Finset.card_eq_one.mp single
    exact singleton_reading_count S
  · obtain ⟨S,hS,T,hT,distinct⟩ := Finset.one_lt_card.mp (show 1 < refs.card by omega)
    rw [Nat.card_range_of_injective, curve_order]
    intro P Q eq
    apply two_reference_x_injective distinct
    exact Prod.ext (congrFun eq ⟨S,hS⟩) (congrFun eq ⟨T,hT⟩)

/-- Among all rational reference points, precisely the group midpoint
gives equal translated abscissae for a pair of distinct points. -/
theorem reference_agreement_iff_midpoint {P Q : curve.Point} (distinct : P ≠ Q)
    (S : curve.Point) :
    (P-S).xRep = (Q-S).xRep ↔ S = ((n+1)/2) • (P+Q) := by
  rw [reference_x_eq_iff, or_iff_right distinct, ← two_nsmul, eq_comm (a := P+Q), half_point_iff]

/-- At each fixed nonzero displacement the midpoint runs through every
rational point once as the starting point varies. -/
theorem reference_agreement_for_displacement {D : curve.Point} (nonzero : D ≠ 0)
    (P S : curve.Point) :
    (P-S).xRep = (P+D-S).xRep ↔ S = P + ((n+1)/2) • D := by
  have distinct : P ≠ P+D := by
    intro eq
    exact nonzero (add_left_cancel (show P+D = P+0 by simpa only [add_zero] using eq.symm))
  have doubleHalf : 2 • (((n+1)/2) • D) = D := (half_point_iff _ _).mpr rfl
  have mid : P + ((n+1)/2) • D = ((n+1)/2) • (P+(P+D)) := by
    apply (half_point_iff _ _).mp
    rw [nsmul_add, doubleHalf, two_nsmul, add_assoc]
  rw [reference_agreement_iff_midpoint distinct, ← mid]

/-- Precisely as many starting points have an agreement as there are
references. This count is identical for every nonzero displacement. -/
theorem reference_agreement_start_count (refs : Finset curve.Point) {D : curve.Point}
    (nonzero : D ≠ 0) :
    Nat.card {P : curve.Point // ∃ S ∈ refs, (P-S).xRep = (P+D-S).xRep} = refs.card := by
  let translate := Equiv.addRight (((n+1)/2) • D)
  let e : {P : curve.Point // ∃ S ∈ refs, (P-S).xRep = (P+D-S).xRep} ≃ ↥refs :=
    translate.subtypeEquiv (fun P => by
      change (∃ S ∈ refs, (P-S).xRep = (P+D-S).xRep) ↔ P + ((n+1)/2) • D ∈ refs
      simp only [reference_agreement_for_displacement nonzero]
      exact ⟨fun ⟨_,hs,eq⟩ => eq ▸ hs, fun h => ⟨_,h,rfl⟩⟩)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The Hamming distance between distinct points' records depends only on
whether their midpoint is in the reference set. -/
theorem reference_disagreement_count (refs : Finset curve.Point) {P Q : curve.Point}
    (distinct : P ≠ Q) :
    (refs.filter (fun S => (P-S).xRep ≠ (Q-S).xRep)).card =
      if ((n+1)/2) • (P+Q) ∈ refs then refs.card-1 else refs.card := by
  have remaining : refs.filter (fun S => (P-S).xRep ≠ (Q-S).xRep) =
      refs.erase (((n+1)/2) • (P+Q)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, reference_agreement_iff_midpoint distinct]
    exact and_comm
  rw [remaining]
  split
  · exact Finset.card_erase_of_mem ‹_›
  · rw [Finset.erase_eq_of_notMem ‹_›]

end TraceCriterion.Secp256k1
