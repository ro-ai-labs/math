import TraceCriterion.FrobeniusBlocks

/-! # Sign choices above a six-point zero-sum relation

A subset records exactly the indices at which a reference lift is negated.
When the group has trivial two-torsion, the sign change preserves the relation
if and only if the corresponding subtotal is zero. For six nonzero points with
distinct values up to sign, any proper nonempty zero subtotal is a triple, and
its complementary triple gives the only other proper nonempty zero subtotal.
-/

open scoped BigOperators

namespace TraceCriterion.Results

variable {G ι : Type*} [AddCommGroup G] [DecidableEq ι]

/-- Change the sign of precisely the points indexed by `s`. -/
def signFlip (P : ι → G) (s : Finset ι) : ι → G :=
  s.piecewise (fun i => -P i) P

/-- Distinct flip sets produce distinct lifts if no point equals its negative. -/
theorem signFlip_injective (P : ι → G) (hn : ∀ i, P i ≠ -P i) :
    Function.Injective (signFlip P) := by
  intro s t h
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp_all [signFlip, Finset.piecewise, (hn i).symm, hn i]

variable [Fintype ι]

/-- All pointwise choices of signs are obtained from flip sets. -/
theorem exists_signFlip_iff (P Q : ι → G) :
    (∃ s, signFlip P s = Q) ↔ ∀ i, Q i = P i ∨ Q i = -P i := by
  classical
  constructor
  · rintro ⟨s, rfl⟩ i
    by_cases h : i ∈ s <;> simp [signFlip, Finset.piecewise, h]
  · intro h
    refine ⟨Finset.univ.filter (fun i => Q i = -P i), funext (fun i => ?_)⟩
    by_cases hi : Q i = -P i
    · simp [signFlip, Finset.piecewise, hi]
    · simpa only [signFlip, Finset.piecewise, Finset.mem_filter, Finset.mem_univ, true_and,
        ite_eq_right hi] using ((h i).resolve_right hi).symm

/-- Negating a subset of a relation preserves its zero sum exactly when the
subtotal is zero, provided the group has trivial two-torsion. -/
theorem signFlip_sum_zero_iff (P : ι → G) (h : ∑ i, P i = 0)
    (h₂ : ∀ Q : G, Q = -Q → Q = 0) (s : Finset ι) :
    (∑ i, signFlip P s i) = 0 ↔ ∑ i ∈ s, P i = 0 := by
  simp only [signFlip, Finset.sum_piecewise, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff,
    Finset.sum_neg_distrib]
  have ht := eq_neg_of_add_eq_zero_right ((Finset.sum_add_sum_compl s P).trans h)
  rw [ht]
  constructor
  · intro hs
    exact h₂ _ (by simpa using (eq_neg_of_add_eq_zero_left hs).symm)
  · intro hs
    simp [hs]

private theorem zero_sum_compl (P : ι → G) (h : ∑ i, P i = 0)
    {s : Finset ι} (hs : ∑ i ∈ s, P i = 0) : ∑ i ∈ sᶜ, P i = 0 := by
  simpa [hs] using (Finset.sum_add_sum_compl s P).trans h

/-- A proper nonempty zero subtotal of a six-point relation uses three indices. -/
theorem six_zero_subset_card (P : ι → G) (h₆ : Fintype.card ι = 6)
    (h : ∑ i, P i = 0) (hn : ∀ i, P i ≠ 0) (hd : ∀ i j, i ≠ j → P i ≠ -P j)
    (s : Finset ι) (he : s ≠ ∅) (hu : s ≠ Finset.univ) (hs : ∑ i ∈ s, P i = 0) :
    s.card = 3 := by
  have hc : sᶜ ≠ ∅ := fun hc => hu ((Finset.compl_eq_empty_iff s).mp hc)
  have := three_le_of_zero_sum P hn hd s (Finset.nonempty_iff_ne_empty.mpr he) hs
  have := three_le_of_zero_sum P hn hd sᶜ (Finset.nonempty_iff_ne_empty.mpr hc)
    (zero_sum_compl P h hs)
  have := Finset.card_compl_add_card s
  omega

omit [Fintype ι] in
/-- If two equal-size subsets with the same sum differ by at most one element
on each side, injectivity forces the subsets to coincide. -/
private theorem eq_of_small_sdiff (P : ι → G) (hi : Function.Injective P)
    {s t : Finset ι} (hc : s.card = t.card) (he : ∑ i ∈ s, P i = ∑ i ∈ t, P i)
    (hd : (s \ t).card ≤ 1) : s = t := by
  by_cases hst : s ⊆ t
  · exact Finset.eq_of_subset_of_card_le hst hc.ge
  obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hst
  have hm := Finset.mem_sdiff.mpr ⟨his, hit⟩
  have hp := Finset.card_pos.mpr (show (s \ t).Nonempty from ⟨i, hm⟩)
  have h₁ : (s \ t).card = 1 := by omega
  have h₂ : (t \ s).card = 1 := (Finset.card_sdiff_comm hc).symm.trans h₁
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h₁
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h₂
  have hsum := Finset.sum_sdiff_eq_sum_sdiff_iff.mpr he
  have hab : a = b := hi (by simpa [ha, hb] using hsum)
  have has : a ∈ s \ t := by simp [ha]
  have hbt : b ∈ t \ s := by simp [hb]
  exact ((Finset.mem_sdiff.mp has).2 (hab ▸ (Finset.mem_sdiff.mp hbt).1)).elim

/-- In a six-point relation with injective point values, zero-sum triples are
unique up to complement. At least two elements of the second triple belong
to one of the first triple and its complement. -/
theorem six_zero_triples_eq_or_compl (P : ι → G) (h₆ : Fintype.card ι = 6)
    (h : ∑ i, P i = 0) (hi : Function.Injective P) {s t : Finset ι}
    (hs : s.card = 3) (ht : t.card = 3)
    (hzs : ∑ i ∈ s, P i = 0) (hzt : ∑ i ∈ t, P i = 0) :
    t = s ∨ t = sᶜ := by
  by_cases hd : (t \ s).card ≤ 1
  · exact Or.inl (eq_of_small_sdiff P hi (ht.trans hs.symm) (hzt.trans hzs.symm) hd)
  · right
    have hc := Finset.card_compl_add_card s
    apply eq_of_small_sdiff P hi (by omega) (hzt.trans (zero_sum_compl P h hzs).symm)
    have hsplit := Finset.card_sdiff_add_card_inter t s
    rw [Finset.sdiff_eq_inter_compl, compl_compl]
    omega

/-- With a zero-sum triple, the four allowed sign choices flip no indices,
all indices, the triple, or its complement. -/
theorem six_signFlip_iff_of_triple (P : ι → G) (h₆ : Fintype.card ι = 6)
    (h : ∑ i, P i = 0) (h₂ : ∀ Q : G, Q = -Q → Q = 0)
    (hn : ∀ i, P i ≠ 0) (hi : Function.Injective P) (hd : ∀ i j, i ≠ j → P i ≠ -P j)
    {s : Finset ι} (hs : s.card = 3) (hzs : ∑ i ∈ s, P i = 0) (t : Finset ι) :
    (∑ i, signFlip P t i) = 0 ↔ t = ∅ ∨ t = Finset.univ ∨ t = s ∨ t = sᶜ := by
  rw [signFlip_sum_zero_iff P h h₂]
  constructor
  · intro hzt
    by_cases he : t = ∅
    · exact Or.inl he
    by_cases hu : t = Finset.univ
    · exact Or.inr (Or.inl hu)
    exact Or.inr (Or.inr (six_zero_triples_eq_or_compl P h₆ h hi hs
      (six_zero_subset_card P h₆ h hn hd t he hu hzt) hzs hzt))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [Finset.sum_empty, h, hzs, zero_sum_compl P h hzs]

/-- In the absence of a zero-sum triple only the two global choices work. -/
theorem six_signFlip_iff_of_no_triple (P : ι → G) (h₆ : Fintype.card ι = 6)
    (h : ∑ i, P i = 0) (h₂ : ∀ Q : G, Q = -Q → Q = 0)
    (hn : ∀ i, P i ≠ 0) (hd : ∀ i j, i ≠ j → P i ≠ -P j)
    (h₃ : ¬ ∃ s : Finset ι, s.card = 3 ∧ ∑ i ∈ s, P i = 0) (t : Finset ι) :
    (∑ i, signFlip P t i) = 0 ↔ t = ∅ ∨ t = Finset.univ := by
  rw [signFlip_sum_zero_iff P h h₂]
  constructor
  · intro hzt
    by_contra! hne
    exact h₃ ⟨t, six_zero_subset_card P h₆ h hn hd t hne.1.ne_empty hne.2 hzt, hzt⟩
  · rintro (rfl | rfl)
    exacts [Finset.sum_empty, h]

/-- The finite set of sign choices preserving the zero sum. -/
noncomputable def zeroSumSignFlips (P : ι → G) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun s => (∑ i, signFlip P s i) = 0

@[simp] theorem mem_zeroSumSignFlips (P : ι → G) (s : Finset ι) :
    s ∈ zeroSumSignFlips P ↔ (∑ i, signFlip P s i) = 0 := by
  classical
  simp [zeroSumSignFlips]

open scoped Classical in
/-- There are four sign choices precisely in the zero-triple case, and two
otherwise. The counts distinguish an indexed lift from its global negative. -/
theorem six_signFlip_card (P : ι → G) (h₆ : Fintype.card ι = 6)
    (h : ∑ i, P i = 0) (h₂ : ∀ Q : G, Q = -Q → Q = 0)
    (hn : ∀ i, P i ≠ 0) (hi : Function.Injective P) (hd : ∀ i j, i ≠ j → P i ≠ -P j) :
    (zeroSumSignFlips P).card =
      if ∃ s : Finset ι, s.card = 3 ∧ ∑ i ∈ s, P i = 0 then 4 else 2 := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases h₃ : ∃ s : Finset ι, s.card = 3 ∧ ∑ i ∈ s, P i = 0
  · rw [ite_eq_left h₃]
    obtain ⟨s, hs, hzs⟩ := h₃
    have he : zeroSumSignFlips P = {∅, Finset.univ, s, sᶜ} := by
      ext t
      simp only [mem_zeroSumSignFlips, six_signFlip_iff_of_triple P h₆ h h₂ hn hi hd hs hzs,
        Finset.mem_insert, Finset.mem_singleton]
    have hc : sᶜ.card = 3 := by
      have := Finset.card_compl_add_card s
      omega
    have hcard (u : Finset ι) (hu : u.card = 3) : u ≠ ∅ ∧ u ≠ Finset.univ := by
      constructor <;> rintro rfl <;> simp [h₆] at hu
    obtain ⟨hse, hsu⟩ := hcard s hs
    obtain ⟨hce, hcu⟩ := hcard sᶜ hc
    rw [he]
    simp [hse.symm, hsu.symm, hce.symm, hcu.symm,
      (compl_ne_self (a := s)).symm, Finset.univ_nonempty.ne_empty.symm]
  · rw [ite_eq_right h₃]
    have he : zeroSumSignFlips P = {∅, Finset.univ} := by
      ext t
      simp only [mem_zeroSumSignFlips, six_signFlip_iff_of_no_triple P h₆ h h₂ hn hd h₃,
        Finset.mem_insert, Finset.mem_singleton]
    rw [he]
    exact Finset.card_pair Finset.univ_nonempty.ne_empty.symm

end TraceCriterion.Results
