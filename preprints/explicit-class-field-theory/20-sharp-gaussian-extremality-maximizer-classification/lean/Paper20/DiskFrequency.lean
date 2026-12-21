import Paper20.DiskAverage

/-!
The frequencies in the table are conditional on divisibility by five.
Subtracting the two sector counts isolates any half-open angular interval.
-/

namespace Paper20
open Paper7 Filter Topology

private lemma index_eq (c : GInt) (m : Fin 128) :
    diskIndex (angularFold c) = .inl m ↔
      5 ∣ c.1 ∧ 5 ∣ c.2 ∧ angularMask (angularFold c) = m := by
  rw [← dvd_abs 5 c.1, ← dvd_abs 5 c.2]
  unfold angularFold diskIndex
  dsimp only
  split
  · exact iff_of_false (fun h => by cases h) (by omega)
  split
  · exact iff_of_false (fun h => by cases h) (by omega)
  · rw [Sum.inl.injEq]
    exact ⟨fun h => ⟨by omega,by omega,h⟩, fun h => h.2.2⟩

/-- The mask branch occurs exactly on Gaussian multiples of five. -/
theorem disk_index_inl_iff (c : GInt) :
    (∃ m, diskIndex (angularFold c) = .inl m) ↔ 5 ∣ c.1 ∧ 5 ∣ c.2 := by
  simp [index_eq]

private def sectorSet (p : GInt → Prop) (θ R : ℝ) : Set GInt :=
  {c ∈ diskSample R | p c ∧ diskAngle (angularFold c) ≤ θ}

private def wedgeSet (p : GInt → Prop) (x y R : ℝ) : Set GInt :=
  {c ∈ diskSample R | p c ∧ x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) ≤ y}

private lemma wedge_card (p : GInt → Prop) (x y R : ℝ) (hxy : x < y) :
    ((wedgeSet p x y R).ncard:ℝ) =
    ((sectorSet p y R).ncard:ℝ) - ((sectorSet p x R).ncard:ℝ) := by
  have he : wedgeSet p x y R = sectorSet p y R \ sectorSet p x R := by
    ext c
    simp only [wedgeSet,sectorSet,Set.mem_ofPred_eq,Set.mem_sdiff,lt_iff_not_ge]
    tauto
  have hs : sectorSet p x R ⊆ sectorSet p y R :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.trans hxy.le⟩
  have hf : (sectorSet p y R).Finite := (disk_finite R).subset fun _ h => h.1.2.2
  have h := Set.ncard_sdiff_add_ncard _ _ hf (hf.subset hs)
  rw [Set.union_eq_self_of_subset_right hs] at h
  rw [he,eq_sub_iff_add_eq,← Nat.cast_add,h]

private lemma normalized_limit (B : ℝ → ℝ) (a K : ℝ) (hK : 0 < K)
    (h : ∀ R : ℝ, 1 ≤ R → |B R - R^2/4 * a| ≤ K*(R+1)) :
    Tendsto (fun R => B R / R^2) atTop (𝓝 (a/4)) := by
  have hz : Tendsto (fun R : ℝ => 2*K/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hr : 0 < R := by linarith
  rw [Real.norm_eq_abs, show B R/R^2 - a/4 = (B R - R^2/4*a)/R^2 by field_simp,
    abs_div,abs_of_pos (by positivity : 0 < R^2), div_le_div_iff₀ (by positivity) hr]
  nlinarith [mul_le_mul_of_nonneg_right (h R hR) hr.le,
    mul_nonneg (show 0 ≤ K*R by positivity) (show 0 ≤ R-1 by linarith)]

private lemma ratio_limit {A B : ℝ → ℝ} {a b : ℝ}
    (hA : Tendsto (fun R => A R / R^2) atTop (𝓝 a))
    (hB : Tendsto (fun R => B R / R^2) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun R => A R / B R) atTop (𝓝 (a/b)) := by
  refine (hA.div hB hb).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact div_div_div_cancel_right₀ (by positivity : R^2 ≠ 0) _ _

private lemma wedge_limit (p : Fin 128 ⊕ Bool → Prop) [DecidablePred p]
    (q : GInt → Prop) (he : ∀ c, p (diskIndex (angularFold c)) ↔ q c)
    (w : ℝ) (hw : ∀ θ : ℝ, diskMix (fun i => if p i then θ else 0) = w*θ)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R => ((wedgeSet q x y R).ncard:ℝ)/R^2) atTop (𝓝 (w*(y-x)/4)) := by
  obtain ⟨K,hK,hs⟩ := disk_sector_count p
  have ht (θ : ℝ) (hl : 0 ≤ θ) (hu : θ ≤ Real.pi/2) :
      Tendsto (fun R => ((sectorSet q θ R).ncard:ℝ)/R^2) atTop (𝓝 (w*θ/4)) := by
    refine normalized_limit _ _ K hK fun R hR => ?_
    have h := hs R θ hR hl hu
    simpa only [sectorSet,he,hw] using h
  have h := (ht y (hx.trans hxy.le) hy).sub (ht x hx (hxy.le.trans hy))
  rw [show w*(y-x)/4 = w*y/4 - w*x/4 by ring]
  simpa only [wedge_card q x y _ hxy,sub_div] using h

private lemma multiple_limit (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R => ((wedgeSet (fun c => 5 ∣ c.1 ∧ 5 ∣ c.2) x y R).ncard:ℝ)/R^2)
      atTop (𝓝 ((1/25)*(y-x)/4)) := by
  classical
  refine wedge_limit (fun i => ∃ m, i = .inl m) _ disk_index_inl_iff _ ?_ x y hx hxy hy
  intro θ
  simp [diskMix]
  rw [← Finset.sum_mul, ← Nat.cast_sum,angular_mass_total]
  ring

private lemma profile_limit (j : Fin 12) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R => ((wedgeSet (fun c => 5 ∣ c.1 ∧ 5 ∣ c.2 ∧
        angularProfileIndex (angularMask (angularFold c)) = j) x y R).ncard:ℝ)/R^2)
      atTop (𝓝 (((angularProfileWeight j:ℝ)/25)*(y-x)/4)) := by
  classical
  refine wedge_limit (fun i => ∃ m, i = .inl m ∧ angularProfileIndex m = j) _
    ?_ _ ?_ x y hx hxy hy
  · intro c
    simp [index_eq,and_assoc]
  · intro θ
    simp [diskMix,mul_ite]
    rw [← Finset.sum_filter,← Finset.sum_mul,← Nat.cast_sum,
      angular_profile_mass,angular_profile_weight]
    push_cast
    ring

/-- In any fixed nonempty half-open wedge of folded directions, the
proportion of primary moduli divisible by five tends to 1/25. -/
theorem disk_multiple_frequency (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R : ℝ =>
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2) ∧ x < diskAngle (angularFold c) ∧
        diskAngle (angularFold c) ≤ y}.ncard : ℝ) /
      ({c ∈ diskSample R | x < diskAngle (angularFold c) ∧
        diskAngle (angularFold c) ≤ y}.ncard : ℝ))
      atTop (𝓝 (1/25)) := by
  have ha := wedge_limit (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) 1
    (by intro θ; simp [disk_mix_const]) x y hx hxy hy
  have hd : 1*(y-x)/4 ≠ 0 := by linarith
  have h := ratio_limit (multiple_limit x y hx hxy hy) ha hd
  rw [show 1/25 * (y-x)/4 / (1*(y-x)/4) = (1/25:ℝ) by field_simp] at h
  simpa only [wedgeSet,true_and] using h

/-- Among those multiples of five the conditional frequency of each
profile is its table weight, independently of the chosen wedge. -/
theorem disk_profile_frequency (j : Fin 12) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R : ℝ =>
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2 ∧
        angularProfileIndex (angularMask (angularFold c)) = j) ∧
        x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) ≤ y}.ncard : ℝ) /
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2) ∧ x < diskAngle (angularFold c) ∧
        diskAngle (angularFold c) ≤ y}.ncard : ℝ))
      atTop (𝓝 (angularProfileWeight j : ℝ)) := by
  have hd : 1/25*(y-x)/4 ≠ 0 := by linarith
  have h := ratio_limit (profile_limit j x y hx hxy hy) (multiple_limit x y hx hxy hy) hd
  rw [show (angularProfileWeight j:ℝ)/25 * (y-x)/4 / (1/25*(y-x)/4) =
    angularProfileWeight j by field_simp] at h
  exact h

private def openWedge (p : GInt → Prop) (x y R : ℝ) : Set GInt :=
  {c ∈ diskSample R | p c ∧ x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) < y}

/-- Inner half-open wedges approach the outer half-open wedge in limiting
mass by continuity in the upper endpoint. -/
private lemma open_limit (p : GInt → Prop) (w x y : ℝ) (hxy : x < y)
    (h : ∀ t : ℝ, x < t → t ≤ y →
      Tendsto (fun R => ((wedgeSet p x t R).ncard:ℝ)/R^2) atTop (𝓝 (w*(t-x)/4))) :
    Tendsto (fun R => ((openWedge p x y R).ncard:ℝ)/R^2) atTop (𝓝 (w*(y-x)/4)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hc : Continuous (fun t : ℝ => w*(t-x)/4) := by fun_prop
    have ht := ((hc.tendsto y).eventually_const_lt ha).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio y))
    have hx : ∀ᶠ t : ℝ in 𝓝[<] y, x < t :=
      (eventually_gt_nhds hxy).filter_mono nhdsWithin_le_nhds
    have hy : ∀ᶠ t : ℝ in 𝓝[<] y, t < y := self_mem_nhdsWithin
    obtain ⟨t, hxt, hty, hat⟩ := (hx.and (hy.and ht)).exists
    filter_upwards [(h t hxt hty.le).eventually_const_lt hat] with R hr
    refine hr.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (sq_nonneg _))
    exact Set.ncard_le_ncard (fun _ hm => ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.trans_lt hty⟩)
      ((disk_finite R).subset fun _ hm => hm.1.2.2)
  · intro a ha
    filter_upwards [(h y hxy le_rfl).eventually_lt_const ha] with R hr
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (sq_nonneg _)) hr
    exact Set.ncard_le_ncard (fun _ hm => ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.le⟩)
      ((disk_finite R).subset fun _ hm => hm.1.2.2)

/-- The profile weights also apply to genuinely open wedges. -/
theorem disk_open_frequency (j : Fin 12) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R : ℝ =>
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2 ∧
        angularProfileIndex (angularMask (angularFold c)) = j) ∧
        x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) < y}.ncard : ℝ) /
      ({c ∈ diskSample R | (5 ∣ c.1 ∧ 5 ∣ c.2) ∧ x < diskAngle (angularFold c) ∧
        diskAngle (angularFold c) < y}.ncard : ℝ))
      atTop (𝓝 (angularProfileWeight j : ℝ)) := by
  have h1 := open_limit _ _ x y hxy (fun t ht hu => profile_limit j x t hx ht (hu.trans hy))
  have h2 := open_limit _ _ x y hxy (fun t ht hu => multiple_limit x t hx ht (hu.trans hy))
  have hd : 1/25*(y-x)/4 ≠ 0 := by linarith
  have h := ratio_limit h1 h2 hd
  rw [show (angularProfileWeight j:ℝ)/25 * (y-x)/4 / (1/25*(y-x)/4) =
    angularProfileWeight j by field_simp] at h
  exact h

/-! Signed sectors. To change the sign of the real coordinate, translate
|s| down one period. The period is 2 modulo 4, so the resulting change in
the primary congruence is exactly canceled by reversing r. -/

private abbrev Signs := Bool × Bool

private def signs (c : GInt) : Signs := (decide (0 < c.1), decide (0 < c.2))

private def shift (a b : Signs) : ℤ := if a.1 = b.1 then 0 else diskPeriod

private def move (a b : Signs) (c : GInt) : GInt :=
  let t := |c.2| - shift a b
  (if a.1 = b.1 then c.1 else -c.1, if b.2 then t else -t)

private lemma move_inj (a b : Signs) {c d : GInt} (hc : signs c = a) (hd : signs d = a)
    (he : move a b c = move a b d) : c = d := by
  have hs := congrArg Prod.snd (hc.trans hd.symm)
  simp only [signs,decide_eq_decide] at hs
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  ext
  · simp only [move] at he1; split at he1 <;> omega
  · simp only [move,abs_eq_max_neg] at he2; split at he2 <;> omega

private lemma move_primary (a b : Signs) (c : GInt) (hc : IsPrimary c)
    (ha : signs c = a) (hs : diskPeriod + (2:ℤ) < |c.2|) :
    IsPrimary (move a b c) ∧ signs (move a b c) = b := by
  obtain ⟨hr,ht⟩ := primary_coords _ hc
  have hq : (diskPeriod:ℤ) = 245310 := by decide
  have he : ((move a b c).1-(move a b c).2-1)%4 = 0 ∧ (move a b c).2%2 = 0 := by
    simp only [move,shift,abs_eq_max_neg]
    split_ifs <;> omega
  constructor
  · obtain ⟨h1,h2⟩ := he
    unfold IsPrimary
    rw [idx8_eq_mod4]
    rcases (show (move a b c).2%4 = 0 ∨ (move a b c).2%4 = 2 by omega) with h | h
    · have h3 : mod4Fin (move a b c).1 = 1 := by apply Fin.ext; unfold mod4Fin; simp only; omega
      have h4 : mod4Fin (move a b c).2 = 0 := by apply Fin.ext; unfold mod4Fin; simp only; omega
      rw [h3,h4]; decide
    · have h3 : mod4Fin (move a b c).1 = 3 := by apply Fin.ext; unfold mod4Fin; simp only; omega
      have h4 : mod4Fin (move a b c).2 = 2 := by apply Fin.ext; unfold mod4Fin; simp only; omega
      rw [h3,h4]; decide
  · subst a
    ext
    · cases h : b.1 <;> simp [signs,move,h] <;> split_ifs <;> omega
    · cases h : b.2 <;> simp [signs,move,h,shift] <;> split_ifs <;> omega

private lemma move_data (a b : Signs) (c : GInt) (hs : diskPeriod + (2:ℤ) < |c.2|) :
    5 < gnorm (move a b c) ∧ gnorm (move a b c) ≤ gnorm c ∧
    diskIndex (angularFold (move a b c)) = diskIndex (angularFold c) ∧
    diskAngle (angularFold (move a b c)) ≤ diskAngle (angularFold c) := by
  have hq : 0 ≤ (diskPeriod:ℤ) := by positivity
  have h1 : |(move a b c).1| = |c.1| := by simp only [move]; split <;> simp
  have h2 : |(move a b c).2| = |c.2| - shift a b := by
    simp only [move,shift]
    split_ifs <;> simp only [abs_eq_max_neg] at * <;> omega
  have hl : 3 ≤ |(move a b c).2| := by rw [h2]; unfold shift; split <;> omega
  have hu : |(move a b c).2| ≤ |c.2| := by rw [h2]; unfold shift; split <;> omega
  refine ⟨?_,?_,?_,?_⟩
  · unfold gnorm; nlinarith [sq_abs (move a b c).2]
  · unfold gnorm
    simp only [← sq,← sq_abs (move a b c).1,← sq_abs (move a b c).2,h1,sq_abs c.1]
    exact add_le_add_right ((pow_le_pow_left₀ (by positivity) hu 2).trans_eq (sq_abs c.2)) _
  · rw [← disk_index_period (angularFold (move a b c)), ← disk_index_period (angularFold c)]
    simp only [angularFold,h1,h2,shift]
    split <;> simp [Int.sub_emod_right]
  · unfold diskAngle
    simp only [angularFold,h1]
    apply Real.arctan_strictMono.monotone
    exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)

private def restrictSigns (p : GInt → Prop) (a : Signs) (c : GInt) : Prop :=
  p c ∧ signs c = a

private lemma sector_finite (p : GInt → Prop) (θ R : ℝ) :
    (sectorSet p θ R).Finite := (disk_finite R).subset fun _ h => h.1.2.2

private lemma signed_sum (p : GInt → Prop) (θ R : ℝ) :
    ((sectorSet p θ R).ncard:ℝ) =
      ∑ a : Signs, ((sectorSet (restrictSigns p a) θ R).ncard:ℝ) := by
  let t := (sector_finite p θ R).toFinset
  have ht : Set.MapsTo signs ↑t ↑(Finset.univ : Finset Signs) := by
    intro c _; rw [Finset.mem_coe]; exact Finset.mem_univ _
  rw [Set.ncard_eq_toFinset_card _ (sector_finite p θ R),
    Finset.card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 2
  ext c
  simp only [Finset.mem_coe, Finset.mem_filter, t, Set.Finite.mem_toFinset, sectorSet,
    Set.mem_ofPred_eq, restrictSigns]
  tauto

private def invariant (p : GInt → Prop) : Prop :=
  ∀ c d, diskIndex (angularFold c) = diskIndex (angularFold d) → (p c ↔ p d)

private lemma signed_compare (p : GInt → Prop) (hp : invariant p) (a b : Signs)
    (θ R : ℝ) (hr : 1 ≤ R) :
    ((sectorSet (restrictSigns p a) θ R).ncard:ℝ) ≤
      ((sectorSet (restrictSigns p b) θ R).ncard:ℝ) + 1000000*(R+1) := by
  let A := sectorSet (restrictSigns p a) θ R
  let B := sectorSet (restrictSigns p b) θ R
  let U := {c ∈ A | diskPeriod + (2:ℤ) < |c.2|}
  let strip : Finset GInt := Finset.Icc (-⌊R⌋) ⌊R⌋ ×ˢ Finset.Icc (-245312:ℤ) 245312
  have hf : U.Finite := (sector_finite _ _ _).subset fun _ h => h.1
  have hU : U.ncard ≤ B.ncard := by
    refine Set.ncard_le_ncard_of_injOn (move a b) ?_ ?_ (sector_finite _ _ _)
    · rintro c ⟨⟨⟨hc,_,hN⟩,⟨h,ha⟩,ht⟩,hs⟩
      obtain ⟨hpr,hb⟩ := move_primary a b c hc ha hs
      obtain ⟨hn,hu,hm,hθ⟩ := move_data a b c hs
      exact ⟨⟨hpr,hn,(Int.cast_le.mpr hu).trans hN⟩,⟨(hp _ _ hm).mpr h,hb⟩,hθ.trans ht⟩
    · exact fun _ hc _ hd he => move_inj a b hc.1.2.1.2 hd.1.2.1.2 he
  have hA : A ⊆ U ∪ (strip : Set GInt) := by
    intro c hc
    by_cases h : diskPeriod + (2:ℤ) < |c.2|
    · exact .inl ⟨hc,h⟩
    right
    have hn : (gnorm c:ℝ) ≤ R^2 := hc.1.2.2
    have hx : |c.1| ≤ ⌊R⌋ := by
      rw [Int.le_floor,Int.cast_abs]
      unfold gnorm at hn
      push_cast at hn
      exact le_of_sq_le_sq (by nlinarith [sq_abs (c.1:ℝ),sq_nonneg (c.2:ℝ)]) (by linarith)
    have hy : |c.2| ≤ 245312 := by
      rw [show (diskPeriod:ℤ) = 245310 by decide] at h; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hx),
      Finset.mem_Icc.mpr (abs_le.mp hy)⟩
  have hb : (strip.card:ℝ) ≤ 1000000*(R+1) := by
    have h1 : 1 ≤ ⌊R⌋ := Int.le_floor.mpr (by simpa using hr)
    unfold strip
    rw [Finset.card_product,Int.card_Icc,Int.card_Icc,Nat.cast_mul]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    norm_num
    linarith [Int.floor_le R]
  have h := (Set.ncard_le_ncard hA (hf.union strip.finite_toSet)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at h
  have he : (A.ncard:ℝ) ≤ (U.ncard:ℝ) + strip.card := by exact_mod_cast h
  exact he.trans (add_le_add (Nat.cast_le.mpr hU) hb)

private lemma signed_compare_all (p : GInt → Prop) (hp : invariant p) (a : Signs)
    (θ R : ℝ) (hr : 1 ≤ R) :
    |((sectorSet (restrictSigns p a) θ R).ncard:ℝ) - ((sectorSet p θ R).ncard:ℝ)/4| ≤
      1000000*(R+1) := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun b _ => signed_compare p hp b a θ R hr
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun b _ => signed_compare p hp a b θ R hr
  have h4 : Fintype.card Signs = 4 := by decide
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,h4,nsmul_eq_mul,Nat.cast_ofNat] at h1 h2
  rw [signed_sum p,abs_le]
  constructor <;> linarith

private lemma signed_open_limit (p : GInt → Prop) (hp : invariant p) (a : Signs)
    (w x y : ℝ) (hxy : x < y)
    (h : ∀ t : ℝ, x < t → t ≤ y →
      Tendsto (fun R => ((wedgeSet p x t R).ncard:ℝ)/R^2) atTop (𝓝 (w*(t-x)/4))) :
    Tendsto (fun R => ((openWedge (restrictSigns p a) x y R).ncard:ℝ)/R^2)
      atTop (𝓝 ((w/4)*(y-x)/4)) := by
  apply open_limit _ _ _ _ hxy
  intro t ht hu
  let err (θ R : ℝ) := ((sectorSet (restrictSigns p a) θ R).ncard:ℝ) -
    ((sectorSet p θ R).ncard:ℝ)/4
  have he (θ : ℝ) : Tendsto (fun R => err θ R / R^2) atTop (𝓝 0) := by
    rw [show (0:ℝ) = 0/4 by norm_num]
    apply normalized_limit (err θ) _ 1000000 (by norm_num)
    intro R hr
    rw [mul_zero,sub_zero]
    exact signed_compare_all p hp a θ R hr
  have hlim := ((he t).sub (he x)).add ((h t ht hu).div_const 4)
  rw [show 0 - 0 + w*(t-x)/4/4 = w/4*(t-x)/4 by ring] at hlim
  refine hlim.congr' (Eventually.of_forall fun R => ?_)
  dsimp only [err]
  rw [wedge_card _ x t R ht, wedge_card _ x t R ht]
  ring

private lemma open_signs (p : GInt → Prop) (u v : Bool) (x y R : ℝ) (hx : 0 ≤ x) :
    openWedge (restrictSigns p (u,v)) x y R =
      {c ∈ diskSample R | (p c ∧ (if u then 0 < c.1 else c.1 < 0) ∧
        (if v then 0 < c.2 else c.2 < 0)) ∧ x < diskAngle (angularFold c) ∧
          diskAngle (angularFold c) < y} := by
  ext c
  simp only [openWedge, restrictSigns, signs, Prod.mk.injEq, Set.mem_ofPred_eq]
  by_cases h : x < diskAngle (angularFold c)
  · have hr : c.1 ≠ 0 := by
      intro he
      simp [diskAngle,angularFold,he] at h
      linarith
    have hs : c.2 ≠ 0 := by
      intro he
      simp [diskAngle,angularFold,he] at h
      linarith
    have h₁ : decide (0 < c.1) = u ↔ (if u then 0 < c.1 else c.1 < 0) := by
      cases u <;> simp; omega
    have h₂ : decide (0 < c.2) = v ↔ (if v then 0 < c.2 else c.2 < 0) := by
      cases v <;> simp; omega
    rw [h₁,h₂]
  · simp [h]

/-- Every open sector in a specified quadrant has the same conditional
profile frequencies. The Boolean parameters select the positive or negative
sign of the real and imaginary coordinates. -/
theorem disk_signed_frequency (j : Fin 12) (u v : Bool) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi/2) :
    Tendsto (fun R : ℝ =>
      ({c ∈ diskSample R | ((5 ∣ c.1 ∧ 5 ∣ c.2 ∧
        angularProfileIndex (angularMask (angularFold c)) = j) ∧
        (if u then 0 < c.1 else c.1 < 0) ∧ (if v then 0 < c.2 else c.2 < 0)) ∧
        x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) < y}.ncard : ℝ) /
      ({c ∈ diskSample R | ((5 ∣ c.1 ∧ 5 ∣ c.2) ∧
        (if u then 0 < c.1 else c.1 < 0) ∧ (if v then 0 < c.2 else c.2 < 0)) ∧
        x < diskAngle (angularFold c) ∧ diskAngle (angularFold c) < y}.ncard : ℝ))
      atTop (𝓝 (angularProfileWeight j : ℝ)) := by
  have hi : invariant (fun c => 5 ∣ c.1 ∧ 5 ∣ c.2) := by
    intro c d h
    dsimp only
    rw [← disk_index_inl_iff, ← disk_index_inl_iff, h]
  have hj : invariant (fun c => 5 ∣ c.1 ∧ 5 ∣ c.2 ∧
      angularProfileIndex (angularMask (angularFold c)) = j) := by
    have he (c : GInt) : (5 ∣ c.1 ∧ 5 ∣ c.2 ∧ angularProfileIndex (angularMask (angularFold c)) = j)
        ↔ ∃ m, diskIndex (angularFold c) = .inl m ∧ angularProfileIndex m = j := by
      simp [index_eq,and_assoc]
    intro c d h
    dsimp only
    rw [he c,he d,h]
  have h1 := signed_open_limit _ hj (u,v) _ x y hxy
    (fun t ht hu => profile_limit j x t hx ht (hu.trans hy))
  have h2 := signed_open_limit _ hi (u,v) _ x y hxy
    (fun t ht hu => multiple_limit x t hx ht (hu.trans hy))
  have hd : 1/25/4*(y-x)/4 ≠ 0 := by linarith
  have h := ratio_limit h1 h2 hd
  rw [show (angularProfileWeight j:ℝ)/25/4 * (y-x)/4 / (1/25/4*(y-x)/4) =
    angularProfileWeight j by field_simp] at h
  simpa only [open_signs _ u v x y _ hx] using h

end Paper20
