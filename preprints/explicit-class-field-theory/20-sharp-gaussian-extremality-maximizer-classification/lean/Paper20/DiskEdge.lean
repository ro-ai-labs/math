import Paper20.ProductEdge

/-!
For the strict disk threshold write |r| = 2i+1 and |s| = 4j+2.
Primarity fixes the sign of r. The parabola condition then becomes
i(i+1) ≤ |s|. Two finite sums sandwich the count, with uniformly
bounded losses in each column and one fixed box around the origin.
-/

namespace Paper20
open Paper7 Finset

private def edgeSet (R : ℝ) : Set GInt :=
  {c | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c : ℝ) ≤ R^2 ∧
    ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
      16 * |KPlusMat M|^2 > gnorm c}

private abbrev Slot := Σ _ : ℕ, ℕ × Bool

private def slotPoint (p : Slot) : GInt :=
  let m := 2*(p.1 : ℤ)+1
  let y := 4*(p.2.1 : ℤ)+2
  (if p.1 % 2 = 0 then -m else m, if p.2.2 then y else -y)

private def slotOf (c : GInt) : Slot :=
  ⟨c.1.natAbs / 2, c.2.natAbs / 4, decide (0 ≤ c.2)⟩

private lemma slot_inj : Function.Injective slotPoint := by
  apply Function.LeftInverse.injective (g := slotOf)
  rintro ⟨i,j,b⟩
  have hx : (slotPoint ⟨i,j,b⟩).1.natAbs / 2 = i := by
    simp only [slotPoint]; split <;> omega
  have hy : (slotPoint ⟨i,j,b⟩).2.natAbs / 4 = j := by
    simp only [slotPoint]; split <;> omega
  have hs : decide (0 ≤ (slotPoint ⟨i,j,b⟩).2) = b := by
    cases b <;> simp [slotPoint] <;> omega
  unfold slotOf
  rw [hx,hy,hs]

private lemma slot_surj (c : GInt) (hc : IsPrimary c) (hs : c.2 % 4 = 2) :
    slotPoint (slotOf c) = c := by
  have hr := (primary_coords c hc).1
  unfold slotOf
  ext <;> simp only [slotPoint,decide_eq_true_eq] <;> split <;> omega

private lemma slot_primary (p : Slot) : IsPrimary (slotPoint p) ∧ (slotPoint p).2 % 4 = 2 := by
  have hx : mod4Fin (slotPoint p).1 = 3 := by
    apply Fin.ext; unfold mod4Fin; simp only [slotPoint]; split <;> omega
  have hs : (slotPoint p).2 % 4 = 2 := by simp only [slotPoint]; split <;> omega
  have hy : mod4Fin (slotPoint p).2 = 2 := by
    apply Fin.ext; unfold mod4Fin; simp only; omega
  refine ⟨?_, hs⟩
  unfold IsPrimary
  rw [idx8_eq_mod4, hx, hy]; decide

private lemma slot_x (p : Slot) : (slotPoint p).1 ^ 2 = 4 * (p.1 * (p.1+1) : ℕ) + (1:ℤ) := by
  simp only [slotPoint, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  split <;> ring

private lemma slot_y (p : Slot) : |(slotPoint p).2| = 4*(p.2.1 : ℤ) + 2 := by
  simp only [slotPoint, abs_eq_max_neg]; split <;> omega

private lemma slot_norm (p : Slot) :
    gnorm (slotPoint p) = 4 * (p.1 * (p.1+1) : ℕ) + (1:ℤ) + (4*(p.2.1:ℤ)+2)^2 := by
  unfold gnorm
  rw [← sq, ← sq, slot_x, ← sq_abs (slotPoint p).2, slot_y]

private noncomputable def columns (R : ℝ) : ℕ := ⌊Real.sqrt (R+1/4) + 1/2⌋₊

private lemma columns_spec (R : ℝ) (hR : 1000 ≤ R) (i : ℕ) :
    i < columns R ↔ ((i * (i+1) : ℕ) : ℝ) ≤ R := by
  unfold columns
  rw [← Nat.succ_le_iff, Nat.le_floor_iff (by positivity)]
  push_cast
  have hs := Real.sq_sqrt (show 0 ≤ R+1/4 by linarith)
  have hn := Real.sqrt_nonneg (R+1/4)
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra! h'
    nlinarith

private def band (k lo hi : ℕ) : Finset GInt :=
  ((range k).sigma fun i => Ico (i*(i+1)/4 + lo) hi ×ˢ (univ : Finset Bool)).image slotPoint

private lemma mem_band {c : GInt} {k lo hi : ℕ} :
    c ∈ band k lo hi ↔ ∃ p : Slot, p.1 < k ∧ p.1*(p.1+1)/4 + lo ≤ p.2.1 ∧
      p.2.1 < hi ∧ slotPoint p = c := by
  simp only [band, mem_image, mem_sigma, mem_range, mem_product, mem_univ, mem_Ico,
    and_true, and_assoc]

private lemma card_band (k lo hi : ℕ) :
    ((band k lo hi).card : ℝ) = ∑ i ∈ range k, ((hi - (i*(i+1)/4 + lo) : ℕ) : ℝ) * 2 := by
  unfold band
  rw [card_image_of_injective _ slot_inj, card_sigma, Nat.cast_sum]
  simp only [card_product, Nat.card_Ico, card_univ, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat]

private def smallBox : Finset GInt :=
  Icc (-30 : ℤ) 30 ×ˢ Icc (-30 : ℤ) 30

private lemma edge_upper (R : ℝ) (hR : 1000 ≤ R) :
    edgeSet R ⊆ ↑(band (columns R) 0 (⌊R⌋₊/4+1) ∪ smallBox) := by
  rintro c ⟨hc, _, hd, hw⟩
  rw [mem_coe, mem_union]
  rcases lt_or_ge (gnorm c) 961 with hn | hn
  · right
    simp only [smallBox, mem_product, mem_Icc]
    unfold gnorm at hn
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith
  left
  obtain ⟨hs,hp⟩ := (product_edge c hc hn).mp hw
  obtain ⟨p,rfl⟩ : ∃ p, slotPoint p = c := ⟨slotOf c, slot_surj c hc hs⟩
  rw [slot_x,slot_y] at hp
  rw [slot_norm] at hd
  have hj : 4*p.2.1 + 2 ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    push_cast at hd ⊢
    nlinarith
  have hi : p.1*(p.1+1) ≤ ⌊R⌋₊ := by omega
  refine mem_band.mpr ⟨p,?_,by omega,by omega,rfl⟩
  exact (columns_spec R hR _).mpr ((Nat.le_floor_iff (by linarith)).mp hi)

/-- Restricting to the indicated integral interval ensures |s| ≥ 34 and
|s| ≤ R−6. The spare six units keep the whole column inside the disk. -/
private lemma edge_lower (R : ℝ) (hR : 1000 ≤ R) :
    ↑(band (columns R) 8 (⌊R⌋₊/4-1)) ⊆ edgeSet R := by
  intro c hc
  obtain ⟨p,hi,hl,hu,rfl⟩ := mem_band.mp hc
  obtain ⟨hp,hs⟩ := slot_primary p
  have hn : 961 ≤ gnorm (slotPoint p) := by
    rw [slot_norm]
    have hj : (34:ℤ) ≤ 4*(p.2.1:ℤ)+2 := by omega
    have hq : (0:ℤ) ≤ (p.1*(p.1+1) : ℕ) := by positivity
    nlinarith
  refine ⟨hp,by omega,?_,(product_edge _ hp hn).mpr ⟨hs,?_⟩⟩
  · have hq := (columns_spec R hR _).mp hi
    have hy : 4*(p.2.1:ℝ)+2 ≤ R-6 := by
      have hh : 4*p.2.1+8 ≤ ⌊R⌋₊ := by omega
      have hh' := (Nat.le_floor_iff (by linarith : 0 ≤ R)).mp hh
      push_cast at hh'
      linarith
    rw [slot_norm]
    push_cast at hq ⊢
    nlinarith [pow_le_pow_left₀ (by positivity) hy 2]
  · rw [slot_x,slot_y]
    omega

private lemma edge_counts (R : ℝ) (hR : 1000 ≤ R) :
    (band (columns R) 8 (⌊R⌋₊/4-1)).card ≤ (edgeSet R).ncard ∧
    (edgeSet R).ncard ≤ (band (columns R) 0 (⌊R⌋₊/4+1)).card + 3721 := by
  have hu := edge_upper R hR
  have hf := (Finset.finite_toSet _).subset hu
  have hb : smallBox.card = 3721 := by
    rw [smallBox, card_product, Int.card_Icc]; decide
  constructor
  · simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard (edge_lower R hR) hf
  · have ht := Set.ncard_le_ncard hu (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at ht
    exact ht.trans ((card_union_le _ _).trans (by rw [hb]))

/-- Each column differs from the continuous approximation by a bounded
amount, even when the lower interval truncates to the empty set. -/
private lemma column_bounds (R : ℝ) (hR : 1000 ≤ R) (q : ℕ) (hq : (q:ℝ) ≤ R) :
    (R - q)/2 - 20 ≤ ((⌊R⌋₊/4 - 1 - (q/4+8) : ℕ) : ℝ) * 2 ∧
    ((⌊R⌋₊/4 + 1 - (q/4+0) : ℕ) : ℝ) * 2 ≤ (R - q)/2 + 4 := by
  let a := ⌊R⌋₊/4 - 1 - (q/4+8)
  let b := ⌊R⌋₊/4 + 1 - (q/4+0)
  have ht := Nat.le_floor hq
  have ha : ⌊R⌋₊ ≤ q + 4*a + 39 := by unfold a; omega
  have hb : q + 4*b ≤ ⌊R⌋₊ + 7 := by unfold b; omega
  have ha' : (⌊R⌋₊ : ℝ) ≤ q + 4*(a:ℝ) + 39 := by exact_mod_cast ha
  have hb' : (q:ℝ) + 4*b ≤ (⌊R⌋₊ : ℝ) + 7 := by exact_mod_cast hb
  constructor
  · linarith only [ha', Nat.lt_floor_add_one R]
  · linarith only [hb', Nat.floor_le (by linarith : 0 ≤ R)]

private lemma column_sum (R : ℝ) (k : ℕ) :
    ∑ i ∈ range k, (R - ((i * (i+1) : ℕ) : ℝ))/2 =
    k*R/2 - ((k:ℝ)^3-k)/6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma edge_sum (R : ℝ) (hR : 1000 ≤ R) :
    let k : ℝ := columns R
    let A := k*R/2 - (k^3-k)/6
    A - 20*k ≤ ((edgeSet R).ncard:ℝ) ∧ ((edgeSet R).ncard:ℝ) ≤ A + 4*k + 3721 := by
  obtain ⟨hl,hu⟩ := edge_counts R hR
  let k := columns R
  let f (i : ℕ) := (R - ((i * (i+1) : ℕ) : ℝ))/2
  have hb (i : ℕ) (hi : i ∈ range k) :=
    column_bounds R hR (i*(i+1)) ((columns_spec R hR i).mp (mem_range.mp hi))
  constructor
  · refine le_trans ?_ (Nat.cast_le.mpr hl)
    rw [card_band]
    calc
      _ = ∑ i ∈ range k, (f i - 20) := by
        unfold f
        rw [sum_sub_distrib,column_sum,sum_const,card_range,nsmul_eq_mul]
        ring
      _ ≤ _ := sum_le_sum fun i hi => (hb i hi).1
  · refine le_trans (Nat.cast_le.mpr hu) ?_
    rw [Nat.cast_add, card_band, Nat.cast_ofNat]
    apply add_le_add_left
    calc
      _ ≤ ∑ i ∈ range k, (f i + 4) := sum_le_sum fun i hi => (hb i hi).2
      _ = _ := by
        unfold f
        rw [sum_add_distrib,column_sum,sum_const,card_range,nsmul_eq_mul]
        ring

private lemma columns_close (R : ℝ) (hR : 1000 ≤ R) :
    Real.sqrt R - 1 ≤ (columns R : ℝ) ∧ (columns R : ℝ) ≤ Real.sqrt R + 1 := by
  have hn := Real.sqrt_nonneg R
  have h1 : Real.sqrt R ≤ Real.sqrt (R+1/4) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (R+1/4) ≤ Real.sqrt R + 1/2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ R)]⟩
  unfold columns
  constructor
  · linarith [Nat.lt_floor_add_one (Real.sqrt (R+1/4) + 1/2)]
  · linarith [Nat.floor_le (show 0 ≤ Real.sqrt (R+1/4) + 1/2 by positivity)]

/-- The count of strict exceedances in the primary disk is R√R/3 with
an explicit error of order √R. The discrepancy from rounding the number
of columns enters quadratically because the linear term cancels. -/
theorem disk_edge_count (R : ℝ) (hR : 1000 ≤ R) :
    |((Set.ncard {c : GInt | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c : ℝ) ≤ R^2 ∧
        ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
          16 * |KPlusMat M|^2 > gnorm c} : ℕ) : ℝ) - R * Real.sqrt R / 3| ≤
      200 * Real.sqrt R := by
  let t := Real.sqrt R
  let k : ℝ := columns R
  let A := k*R/2 - (k^3-k)/6
  have ht : 31 ≤ t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have ht2 : t^2 = R := Real.sq_sqrt (by linarith)
  obtain ⟨hl,hu⟩ := columns_close R hR
  have hk : 0 ≤ k := by positivity
  have he : (k-t)^2 ≤ 1 := by
    have h1 : 0 ≤ 1-(k-t) := by linarith
    have h2 : 0 ≤ 1+(k-t) := by linarith
    nlinarith [mul_nonneg h1 h2]
  have hmul := mul_le_mul_of_nonneg_right he (show 0 ≤ k+2*t by linarith)
  have hpos := mul_nonneg (sq_nonneg (k-t)) (show 0 ≤ k+2*t by linarith)
  have hdiff : A - R*t/3 = (k - (k-t)^2*(k+2*t))/6 := by
    unfold A
    linear_combination (t/3 - k/2)*ht2
  obtain ⟨hlo,hhi⟩ := edge_sum R hR
  change A - 20*k ≤ ((edgeSet R).ncard:ℝ) at hlo
  change ((edgeSet R).ncard:ℝ) ≤ A + 4*k + 3721 at hhi
  change |((edgeSet R).ncard:ℝ) - R*t/3| ≤ 200*t
  rw [abs_le]
  constructor <;> linarith

end Paper20
