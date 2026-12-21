import Paper20.DiskCRT

/-!
For odd x and positive even y there are exactly two primary points whose
coordinatewise absolute values equal (x,y). The real axis and the disk
of squared radius five are the only boundary corrections.
-/

namespace Paper20
open Paper7 Finset

private lemma disk_coord {R : ℝ} {c : GInt} (h : (gnorm c : ℝ) ≤ R^2) :
    |c.1| ≤ ⌊|R|⌋ ∧ |c.2| ≤ ⌊|R|⌋ := by
  unfold gnorm at h
  push_cast at h
  rw [Int.le_floor, Int.le_floor, Int.cast_abs, Int.cast_abs]
  exact ⟨sq_le_sq.mp (by nlinarith [sq_nonneg (c.2:ℝ)]),
    sq_le_sq.mp (by nlinarith [sq_nonneg (c.1:ℝ)])⟩

/-- All lattice points in a bounded disk form a finite set. -/
theorem disk_finite (R : ℝ) : {c : GInt | (gnorm c:ℝ) ≤ R^2}.Finite := by
  let I := Icc (-⌊|R|⌋) ⌊|R|⌋
  refine (finite_toSet (I ×ˢ I)).subset ?_
  intro c hc
  obtain ⟨hx,hy⟩ := disk_coord (R := R) (c := c) hc
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hx), mem_Icc.mpr (abs_le.mp hy)⟩

private def offAxis (R : ℝ) (p : GInt → Prop) : Set GInt :=
  {c | IsPrimary c ∧ c.2 ≠ 0 ∧ (gnorm c:ℝ) ≤ R^2 ∧ p (angularFold c)}

private def quadrant (R : ℝ) (p : GInt → Prop) : Set GInt :=
  {c | 0 < c.1 ∧ 0 < c.2 ∧ (gnorm c:ℝ) ≤ R^2 ∧ c.1%2 = 1 ∧ c.2%2 = 0 ∧ p c}

private lemma primary_of_coords (c : GInt) (hx : (c.1-c.2-1)%4 = 0)
    (hy : c.2%2 = 0) : IsPrimary c := by
  unfold IsPrimary
  rw [idx8_eq_mod4]
  rcases (show c.2%4 = 0 ∨ c.2%4 = 2 by omega) with h | h
  · have hr : mod4Fin c.1 = 1 := by apply Fin.ext; unfold mod4Fin; simp only; omega
    have hs : mod4Fin c.2 = 0 := by apply Fin.ext; unfold mod4Fin; simp only; omega
    rw [hr,hs]; decide
  · have hr : mod4Fin c.1 = 3 := by apply Fin.ext; unfold mod4Fin; simp only; omega
    have hs : mod4Fin c.2 = 2 := by apply Fin.ext; unfold mod4Fin; simp only; omega
    rw [hr,hs]; decide

private lemma fold_norm (c : GInt) : gnorm (angularFold c) = gnorm c := by
  simp only [gnorm,angularFold,← sq,sq_abs]

private lemma fold_count (R : ℝ) (p : GInt → Prop) :
    (offAxis R p).ncard = 2*(quadrant R p).ncard := by
  have he : (offAxis R p).ncard = ((quadrant R p) ×ˢ (Set.univ : Set Bool)).ncard := by
    refine Set.ncard_congr (fun c _ => (angularFold c, decide (0 < c.2))) ?_ ?_ ?_
    · rintro c ⟨hc,hy,hN,hp⟩
      obtain ⟨hx,hs⟩ := primary_coords _ hc
      refine ⟨⟨?_,?_,by rwa [fold_norm],?_,?_,hp⟩,Set.mem_univ _⟩ <;>
        simp only [angularFold,abs_eq_max_neg] <;> omega
    · rintro c d ⟨hc,hy,_,_⟩ ⟨hd,hz,_,_⟩ h
      obtain ⟨hx,hs⟩ := primary_coords _ hc
      obtain ⟨hw,ht⟩ := primary_coords _ hd
      simp only [Prod.mk.injEq,angularFold,abs_eq_max_neg,decide_eq_decide] at h
      ext <;> omega
    · rintro ⟨u,b⟩ ⟨⟨hx,hy,hN,hr,hs,hp⟩,_⟩
      dsimp only at hx hy hN hr hs hp
      let x : ℤ := if (u.1-u.2-1)%4 = 0 then u.1 else -u.1
      let y : ℤ := if b then u.2 else -u.2
      have hy' : y ≠ 0 ∧ y%2 = 0 ∧ (y-u.2)%4 = 0 := by
        unfold y; split <;> omega
      have hc : IsPrimary (x,y) := by
        apply primary_of_coords _ _ hy'.2.1
        simp only [x]; split <;> omega
      have hf : angularFold (x,y) = u := by
        ext <;> simp only [angularFold,x,y,abs_eq_max_neg] <;> split <;> omega
      refine ⟨(x,y),⟨hc,hy'.1,?_,by rwa [hf]⟩,?_⟩
      · rwa [← fold_norm, hf]
      · simp only [hf,Prod.mk.injEq,true_and]
        cases b <;> simp [y] <;> omega
  rw [he,Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_bool,mul_comm]

private def diskIndex (x : ℤ) : Fin diskPeriod :=
  ⟨(x % diskPeriod).toNat, by
    have := Int.emod_lt_of_pos x (by decide : 0 < (diskPeriod:ℤ))
    have : 0 < diskPeriod := by decide
    omega⟩

private lemma disk_index_iff (x : ℤ) (a : Fin diskPeriod) :
    diskIndex x = a ↔ x % diskPeriod = a.val := by
  rw [Fin.ext_iff]
  change (x % diskPeriod).toNat = a.val ↔ _
  have := Int.emod_nonneg x (by decide : (diskPeriod:ℤ) ≠ 0)
  omega

private lemma residue_parity {x : ℤ} {a : Fin diskPeriod} (h : x % diskPeriod = a.val) :
    x % 2 = (a.val:ℤ) % 2 := by
  rw [← h, Int.emod_emod_of_dvd _ (by decide : (2:ℤ) ∣ diskPeriod)]

private lemma pair_count {d : ℕ} (t : Finset GInt) (j : GInt → Fin d × Fin d) :
    (t.card : ℝ) = ∑ a : Fin d, ∑ b : Fin d, ({c ∈ t | j c = (a,b)}.card : ℝ) := by
  have hj : Set.MapsTo j ↑t ↑(univ : Finset (Fin d × Fin d)) := by
    intro c _
    rw [mem_coe]
    exact mem_univ _
  rw [card_eq_sum_card_fiberwise hj,Fintype.sum_prod_type,Nat.cast_sum]
  simp only [Nat.cast_sum]

private lemma quadrant_sum (R : ℝ) (p : GInt → Prop) :
    ((quadrant R p).ncard:ℝ) = ∑ a : Fin diskPeriod, ∑ b : Fin diskPeriod,
      if (a.val:ℤ)%2 = 1 ∧ (b.val:ℤ)%2 = 0 then
        (Set.ncard {c : GInt | 0 < c.1 ∧ 0 < c.2 ∧ (gnorm c:ℝ) ≤ R^2 ∧
          c.1 % diskPeriod = a.val ∧ c.2 % diskPeriod = b.val ∧ p c} : ℝ)
      else 0 := by
  have hf : (quadrant R p).Finite := (disk_finite R).subset fun _ h => h.2.2.1
  let j (c : GInt) := (diskIndex c.1,diskIndex c.2)
  rw [Set.ncard_eq_toFinset_card _ hf, pair_count _ j]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  rw [← Set.ncard_coe_finset]
  split
  · rename_i h
    congr 2
    ext c
    simp only [mem_coe,mem_filter,Set.Finite.mem_toFinset,quadrant,Set.mem_ofPred,
      j,Prod.mk.injEq,disk_index_iff]
    constructor
    · rintro ⟨⟨hx,hy,hN,_,_,hp⟩,ha,hb⟩
      exact ⟨hx,hy,hN,ha,hb,hp⟩
    · rintro ⟨hx,hy,hN,ha,hb,hp⟩
      exact ⟨⟨hx,hy,hN,(residue_parity ha).trans h.1,(residue_parity hb).trans h.2,hp⟩,ha,hb⟩
  · rename_i h
    suffices he : {c ∈ hf.toFinset | j c = (a,b)} = ∅ by simp [he]
    apply eq_empty_of_forall_notMem
    intro c
    simp only [mem_filter,Set.Finite.mem_toFinset,quadrant,Set.mem_ofPred,
      j,Prod.mk.injEq,disk_index_iff]
    rintro ⟨⟨_,_,_,hr,hs,_⟩,ha,hb⟩
    exact h ⟨(residue_parity ha).symm.trans hr,(residue_parity hb).symm.trans hs⟩

/-- Folding a primary disk into the positive quadrant gives multiplicity
two on the odd-even residue classes. The bound accounts for the real
axis and the omitted moduli of norm at most five, uniformly in p. -/
theorem disk_fold_count (R : ℝ) (hR : 1 ≤ R) (p : GInt → Prop) :
    |(Set.ncard {c : GInt | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c:ℝ) ≤ R^2 ∧
        p (angularFold c)} : ℝ) -
      2 * ∑ a : Fin diskPeriod, ∑ b : Fin diskPeriod,
        if (a.val:ℤ)%2 = 1 ∧ (b.val:ℤ)%2 = 0 then
          (Set.ncard {c : GInt | 0 < c.1 ∧ 0 < c.2 ∧ (gnorm c:ℝ) ≤ R^2 ∧
            c.1 % diskPeriod = a.val ∧ c.2 % diskPeriod = b.val ∧ p c} : ℝ)
        else 0| ≤ 100 * (R+1) := by
  let s := {c : GInt | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c:ℝ) ≤ R^2 ∧ p (angularFold c)}
  have hs : s.Finite := (disk_finite R).subset fun _ h => h.2.2.1
  have ht : (offAxis R p).Finite := (disk_finite R).subset fun _ h => h.2.2.1
  let axis : Finset GInt := Icc (-⌊R⌋) ⌊R⌋ ×ˢ {(0:ℤ)}
  let box : Finset GInt := Icc (-2:ℤ) 2 ×ˢ Icc (-2:ℤ) 2
  have hu : s ⊆ offAxis R p ∪ (axis : Set GInt) := by
    rintro c ⟨hc,_,hN,hp⟩
    by_cases h : c.2 = 0
    · have h1 := (disk_coord (c := c) (R := R) hN).1
      rw [abs_of_pos (by linarith : 0 < R)] at h1
      exact .inr (mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp h1),mem_singleton.mpr h⟩)
    · exact .inl ⟨hc,h,hN,hp⟩
  have hl : offAxis R p ⊆ s ∪ (box : Set GInt) := by
    rintro c ⟨hc,_,hN,hp⟩
    by_cases h : 5 < gnorm c
    · exact .inl ⟨hc,h,hN,hp⟩
    right
    simp only [box,mem_coe,mem_product,mem_Icc]
    unfold gnorm at h
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith
  have hl' := (Set.ncard_le_ncard hl (hs.union box.finite_toSet)).trans (Set.ncard_union_le _ _)
  have hu' := (Set.ncard_le_ncard hu (ht.union axis.finite_toSet)).trans (Set.ncard_union_le _ _)
  have hb : box.card = 25 := by unfold box; rw [card_product,Int.card_Icc]; decide
  have ha : (axis.card:ℝ) ≤ 2*R+1 := by
    have hr : 1 ≤ ⌊R⌋ := by exact Int.le_floor.mpr (by simpa using hR)
    unfold axis
    rw [card_product,card_singleton,mul_one,Int.card_Icc]
    have h' : (⌊R⌋ + 1 - -⌊R⌋).toNat = (2*⌊R⌋+1).toNat := by omega
    rw [h', ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le R]
  rw [Set.ncard_coe_finset,hb] at hl'
  rw [Set.ncard_coe_finset] at hu'
  have hl'' : ((offAxis R p).ncard:ℝ) ≤ (s.ncard:ℝ) + 25 := by exact_mod_cast hl'
  have hu'' : (s.ncard:ℝ) ≤ ((offAxis R p).ncard:ℝ) + (axis.card:ℝ) := by exact_mod_cast hu'
  have he : ((offAxis R p).ncard:ℝ) = 2*((quadrant R p).ncard:ℝ) := by
    exact_mod_cast fold_count R p
  rw [← quadrant_sum,← he,abs_le]
  change -(100*(R+1)) ≤ (s.ncard:ℝ) - ((offAxis R p).ncard:ℝ) ∧ _
  constructor <;> linarith

end Paper20
