module

public import Paper20.DiskSector
public import Paper20.DiskValue
import Mathlib.Tactic

/-!
A sublevel condition on a linear form cuts a closed angular interval
into at most two closed intervals. Applying this twice for its absolute
value and iterating gives a uniform discrepancy bound for finite maxima.
-/

namespace Paper20
open Real MeasureTheory

private def samples (R : ℝ) (q a b : ℤ) (S : Set ℝ) : Set (ℤ × ℤ) :=
  {c | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
    c.1 % q = a ∧ c.2 % q = b ∧ Real.arctan ((c.2:ℝ) / c.1) ∈ S}

private lemma samples_finite (R : ℝ) (q a b : ℤ) (S : Set ℝ) :
    (samples R q a b S).Finite := by
  apply ((Set.finite_Icc (0:ℤ) ⌈|R|⌉).prod (Set.finite_Icc (0:ℤ) ⌈|R|⌉)).subset
  rintro ⟨x,y⟩ ⟨hx,hy,h,_,_,_⟩
  have hc := Int.le_ceil |R|
  dsimp only at h
  push_cast at h
  have h1 : (x:ℝ) ≤ (⌈|R|⌉:ℝ) := by
    refine le_trans ?_ hc
    nlinarith [sq_abs R, abs_nonneg R, sq_nonneg (y:ℝ)]
  have h2 : (y:ℝ) ≤ (⌈|R|⌉:ℝ) := by
    refine le_trans ?_ hc
    nlinarith [sq_abs R, abs_nonneg R, sq_nonneg (x:ℝ)]
  exact ⟨⟨hx.le, by exact_mod_cast h1⟩, ⟨hy.le, by exact_mod_cast h2⟩⟩

private noncomputable def sectorError (R : ℝ) (q a b : ℤ) (S : Set ℝ) : ℝ :=
  ((samples R q a b S).ncard : ℝ) - R^2 * volume.real S / (2*(q:ℝ)^2)

private lemma zero_error (R : ℝ) (q a b : ℤ) : sectorError R q a b ∅ = 0 := by
  simp [sectorError, samples]

private lemma samples_swap (R l : ℝ) (q a b : ℤ) :
    (samples R q a b (Set.Ici l)).ncard =
      (samples R q b a (Set.Iic (π/2-l))).ncard := by
  have hangle (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
      l ≤ Real.arctan ((y:ℝ) / x) ↔ Real.arctan ((x:ℝ) / y) ≤ π/2-l := by
    have hr := Real.arctan_inv_of_pos (show (0:ℝ) < y/x by positivity)
    rw [inv_div] at hr
    rw [hr]
    constructor <;> intro <;> linarith
  have he : Prod.swap '' samples R q a b (Set.Ici l) =
      samples R q b a (Set.Iic (π/2-l)) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨u,v⟩, ⟨hu,hv,hr,ha,hb,ht⟩, h⟩
      cases h
      exact ⟨hv,hu,by simpa only [add_comm] using hr,hb,ha,(hangle u v hu hv).mp ht⟩
    · rintro ⟨hx,hy,hr,hb,ha,ht⟩
      exact ⟨(y,x), ⟨hy,hx,by simpa only [add_comm] using hr,ha,hb,(hangle y x hy hx).mpr ht⟩,rfl⟩
  rw [← he, Set.ncard_image_of_injective _ Prod.swap_injective]

private lemma interval_error (R : ℝ) (q a b : ℤ)
    (hR : 1 ≤ R) (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q)
    (hb : 0 ≤ b) (hb' : b < q) (l u : ℝ)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ π/2) :
    |sectorError R q a b (Set.Icc l u)| ≤ 30*(R+1) := by
  have left : |((samples R q a b (Set.Iic u)).ncard : ℝ) -
      R^2*u/(2*(q:ℝ)^2)| ≤ 10*(R+1) :=
    disk_sector R u q a b hR hq ha ha' hb hb' (hl.trans hlu) hu
  have right : |((samples R q a b (Set.Ici l)).ncard : ℝ) -
      R^2*(π/2-l)/(2*(q:ℝ)^2)| ≤ 10*(R+1) := by
    rw [samples_swap]
    exact disk_sector R _ q b a hR hq hb hb' ha ha' (by linarith) (by linarith)
  have both : |((samples R q a b (Set.Iic (π/2))).ncard : ℝ) -
      R^2*(π/2)/(2*(q:ℝ)^2)| ≤ 10*(R+1) :=
    disk_sector R _ q a b hR hq ha ha' hb hb' (by positivity) le_rfl
  have hcup : samples R q a b (Set.Iic u) ∪ samples R q a b (Set.Ici l) =
      samples R q a b (Set.Iic (π/2)) := by
    ext z
    have h := (Real.arctan_lt_pi_div_two ((z.2:ℝ)/z.1)).le
    have h' : Real.arctan ((z.2:ℝ)/z.1) ≤ u ∨ l ≤ Real.arctan ((z.2:ℝ)/z.1) := by
      exact (le_total _ _).imp_right (hlu.trans ·)
    simp only [samples, Set.mem_union, Set.mem_ofPred, Set.mem_Iic, Set.mem_Ici]
    tauto
  have hcap : samples R q a b (Set.Iic u) ∩ samples R q a b (Set.Ici l) =
      samples R q a b (Set.Icc l u) := by
    ext z
    simp only [samples, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc]
    tauto
  have he := Set.ncard_union_add_ncard_inter _ _
    (samples_finite R q a b (Set.Iic u)) (samples_finite R q a b (Set.Ici l))
  rw [hcup, hcap] at he
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at he'
  unfold sectorError
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hlu)]
  rw [show R^2*(u-l)/(2*(q:ℝ)^2) =
    R^2*u/(2*(q:ℝ)^2) + R^2*(π/2-l)/(2*(q:ℝ)^2) - R^2*(π/2)/(2*(q:ℝ)^2) by ring]
  have ha := abs_le.mp left
  have hb := abs_le.mp right
  have hc := abs_le.mp both
  apply abs_le.mpr
  constructor <;> linarith

private lemma error_union (R : ℝ) (q a b : ℤ) {S T : Set ℝ}
    (hS : IsCompact S) (hT : IsCompact T) (hd : Disjoint S T) :
    sectorError R q a b (S ∪ T) = sectorError R q a b S + sectorError R q a b T := by
  have he : samples R q a b (S ∪ T) = samples R q a b S ∪ samples R q a b T := by
    ext z
    simp only [samples, Set.mem_ofPred, Set.mem_union]
    tauto
  have hd' : Disjoint (samples R q a b S) (samples R q a b T) := by
    rw [Set.disjoint_left]
    rintro z ⟨_,_,_,_,_,hs⟩ ⟨_,_,_,_,_,ht⟩
    exact Set.disjoint_left.mp hd hs ht
  unfold sectorError
  rw [he, Set.ncard_union_eq hd' (samples_finite _ _ _ _ _) (samples_finite _ _ _ _ _),
    Nat.cast_add, measureReal_union hd hT.measurableSet hS.measure_lt_top.ne hT.measure_lt_top.ne]
  ring

private noncomputable def linearAngle (v : ℝ × ℝ) (x : ℝ) : ℝ :=
  v.1 * cos x + v.2 * sin x

/-- Above a nonnegative threshold a linear form cuts out an interval.
The two sine coefficients give positive interpolation weights with sum
at least one on the intervening arc. -/
private lemma arc_between (v : ℝ × ℝ) {z x y t : ℝ}
    (hz : 0 ≤ z) (hx : 0 ≤ x) (ht : t ≤ π/2) (hy : x ≤ y) (hy' : y ≤ t)
    (h₁ : z < linearAngle v x) (h₂ : z < linearAngle v t) :
    z < linearAngle v y := by
  rcases hy.eq_or_lt with h | h
  · exact h ▸ h₁
  rcases hy'.eq_or_lt with h' | h'
  · exact h'.symm ▸ h₂
  have hs : 0 < sin (t-x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have ha : 0 < sin (t-y) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hb : 0 < sin (y-x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hw : sin (t-x) ≤ sin (t-y) + sin (y-x) := by
    rw [show t-x = (t-y)+(y-x) by ring, Real.sin_add]
    exact add_le_add (mul_le_of_le_one_right ha.le (Real.cos_le_one _))
      (mul_le_of_le_one_left hb.le (Real.cos_le_one _))
  have he : sin (t-x)*linearAngle v y =
      sin (t-y)*linearAngle v x + sin (y-x)*linearAngle v t := by
    unfold linearAngle
    simp only [Real.sin_sub]
    ring
  apply lt_of_mul_lt_mul_left _ hs.le
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hw hz,
    mul_lt_mul_of_pos_left h₁ ha, mul_lt_mul_of_pos_left h₂ hb]

private def onIntervals (R : ℝ) (q a b : ℤ) (T : Set ℝ) (K : ℝ) : Prop :=
  ∀ S : Set ℝ, IsCompact S → S.OrdConnected → S ⊆ Set.Icc 0 (π/2) →
    |sectorError R q a b (S ∩ T)| ≤ K

private lemma cut_interval {R K z : ℝ} {q a b : ℤ} {T : Set ℝ}
    (h : onIntervals R q a b T K) (hK : 0 ≤ K) (hT : IsClosed T)
    (v : ℝ × ℝ) (hz : 0 ≤ z) :
    onIntervals R q a b (T ∩ {x | linearAngle v x ≤ z}) (2*K) := by
  intro S hS ho hq
  let U := {x | linearAngle v x ≤ z}
  have hU : IsClosed U := isClosed_le (by unfold linearAngle; fun_prop) continuous_const
  by_cases hall : S ⊆ U
  · have he : S ∩ (T ∩ U) = S ∩ T := by
      exact Set.Subset.antisymm
        (fun _ hx => ⟨hx.1, hx.2.1⟩) (fun _ hx => ⟨hx.1, hx.2, hall hx.1⟩)
    rw [he]
    exact (h S hS ho hq).trans (by linarith)
  obtain ⟨t, ht, htu⟩ := Set.not_subset.mp hall
  have hgt : z < linearAngle v t := lt_of_not_ge htu
  let A := S ∩ (U ∩ Set.Iic t)
  let B := S ∩ (U ∩ Set.Ici t)
  have hA : IsCompact A := hS.inter_right (hU.inter isClosed_Iic)
  have hB : IsCompact B := hS.inter_right (hU.inter isClosed_Ici)
  have hoA : A.OrdConnected := by
    constructor
    intro x hx y hy w hw
    refine ⟨ho.out hx.1 hy.1 hw, ?_, hw.2.trans hy.2.2⟩
    by_contra hn
    exact (arc_between v hz (hq (ho.out hx.1 hy.1 hw)).1 (hq ht).2
      hw.2 hy.2.2 (lt_of_not_ge hn) hgt).not_ge hy.2.1
  have hoB : B.OrdConnected := by
    constructor
    intro x hx y hy w hw
    refine ⟨ho.out hx.1 hy.1 hw, ?_, le_trans hx.2.2 hw.1⟩
    by_contra hn
    exact (arc_between v hz (hq ht).1 (hq (ho.out hx.1 hy.1 hw)).2
      hx.2.2 hw.1 hgt (lt_of_not_ge hn)).not_ge hx.2.1
  have hd : Disjoint (A ∩ T) (B ∩ T) := by
    rw [Set.disjoint_left]
    intro x ha hb
    have he : x = t := le_antisymm ha.1.2.2 hb.1.2.2
    exact htu (he ▸ ha.1.2.1)
  have he : S ∩ (T ∩ U) = (A ∩ T) ∪ (B ∩ T) := by
    ext x
    have := le_total x t
    simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    tauto
  rw [he, error_union _ _ _ _ (hA.inter_right hT) (hB.inter_right hT) hd, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h A hA hoA (fun _ hx => hq hx.1))
    (h B hB hoB (fun _ hx => hq hx.1)))

private lemma interval_base (R : ℝ) (q a b : ℤ)
    (hR : 1 ≤ R) (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q)
    (hb : 0 ≤ b) (hb' : b < q) :
    onIntervals R q a b Set.univ (30*(R+1)) := by
  intro S hS ho hd
  rw [Set.inter_univ]
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, zero_error, abs_zero]; linarith
  obtain ⟨l, hl⟩ := hS.exists_isLeast h
  obtain ⟨u, hu⟩ := hS.exists_isGreatest h
  have he : S = Set.Icc l u :=
    Set.Subset.antisymm (fun _ hx => ⟨hl.2 hx, hu.2 hx⟩) (ho.out hl.1 hu.1)
  rw [he]
  exact interval_error R q a b hR hq ha ha' hb hb' l u (hd hl.1).1 (hl.2 hu.1) (hd hu.1).2

private lemma forms_bound (R z : ℝ) (q a b : ℤ)
    (hR : 1 ≤ R) (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q)
    (hb : 0 ≤ b) (hb' : b < q) (L : Finset (ℝ × ℝ)) (hz : 0 ≤ z) :
    let T := {x | ∀ v ∈ L, |linearAngle v x| ≤ z}
    IsClosed T ∧ onIntervals R q a b T ((4:ℝ)^L.card * 30 * (R+1)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true,
        Finset.card_empty, pow_zero, one_mul]
      exact ⟨isClosed_univ, interval_base R q a b hR hq ha ha' hb hb'⟩
  | @insert v L hv ih =>
      let T := {x | ∀ w ∈ L, |linearAngle w x| ≤ z}
      have he : {x | ∀ w ∈ insert v L, |linearAngle w x| ≤ z} =
          (T ∩ {x | linearAngle v x ≤ z}) ∩ {x | linearAngle (-v) x ≤ z} := by
        ext x
        have hn : linearAngle (-v) x = -linearAngle v x := by simp [linearAngle]; ring
        simp only [T, Set.mem_ofPred, Finset.forall_mem_insert, Set.mem_inter_iff, abs_le, hn,
          neg_le]
        tauto
      have hclosed (w : ℝ × ℝ) : IsClosed {x | linearAngle w x ≤ z} :=
        isClosed_le (by unfold linearAngle; fun_prop) continuous_const
      have hk : 0 ≤ (4:ℝ)^L.card * 30 * (R+1) := by
        have : 0 ≤ R := by linarith
        positivity
      have hT := ih.1.inter (hclosed v)
      have h1 := cut_interval ih.2 hk ih.1 v hz
      have h2 := cut_interval h1 (by positivity) hT (-v) hz
      dsimp only
      rw [he, Finset.card_insert_of_notMem hv, pow_succ,
        show (4:ℝ)^L.card * 4 * 30 * (R+1) = 2*(2*(4^L.card*30*(R+1))) by ring]
      exact ⟨hT.inter (hclosed (-v)), h2⟩

private lemma diskValue_cut (L : Finset (ℝ × ℝ)) (x z : ℝ) :
    diskValue L x ≤ z ↔ 0 ≤ z ∧ ∀ v ∈ L, |linearAngle v x| ≤ z := by
  classical
  simp [diskValue, Finset.sup'_le_iff, linearAngle]

/-- The sublevel count for a finite maximum of absolute linear forms
has error O(R+1), uniformly over all real thresholds. -/
public theorem disk_envelope (L : Finset (ℝ × ℝ)) (q a b : ℤ)
    (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q) (hb : 0 ≤ b) (hb' : b < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |((Set.ncard {c : ℤ × ℤ | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
        c.1 % q = a ∧ c.2 % q = b ∧ diskValue L (Real.arctan ((c.2:ℝ) / c.1)) ≤ z} : ℕ) : ℝ)
        - R^2 * diskArea L z / (2*(q:ℝ)^2)| ≤ K*(R+1) := by
  refine ⟨4^L.card * 30, by positivity, ?_⟩
  intro R z hR
  let T := {x | ∀ v ∈ L, |linearAngle v x| ≤ z}
  let D := Set.Icc (0:ℝ) (π/2)
  have he : {c : ℤ × ℤ | 0 < c.1 ∧ 0 < c.2 ∧ ((c.1*c.1+c.2*c.2 : ℤ) : ℝ) ≤ R^2 ∧
        c.1 % q = a ∧ c.2 % q = b ∧ diskValue L (Real.arctan ((c.2:ℝ) / c.1)) ≤ z} =
      samples R q a b {x | x ∈ D ∧ diskValue L x ≤ z} := by
    ext c
    constructor
    · rintro ⟨hx,hy,hr,h1,h2,ht⟩
      exact ⟨hx,hy,hr,h1,h2,⟨(Real.arctan_pos.mpr (by positivity)).le,
        (Real.arctan_lt_pi_div_two _).le⟩,ht⟩
    · rintro ⟨hx,hy,hr,h1,h2,_,ht⟩
      exact ⟨hx,hy,hr,h1,h2,ht⟩
  rw [he]
  change |sectorError R q a b {x | x ∈ D ∧ diskValue L x ≤ z}| ≤ _
  by_cases hz : 0 ≤ z
  · have eq : {x | x ∈ D ∧ diskValue L x ≤ z} = D ∩ T := by
      ext x
      simp only [T, Set.mem_ofPred, Set.mem_inter_iff, diskValue_cut, hz, true_and]
    rw [eq]
    exact (forms_bound R z q a b hR hq ha ha' hb hb' L hz).2
      D isCompact_Icc Set.ordConnected_Icc Set.Subset.rfl
  · have eq : {x | x ∈ D ∧ diskValue L x ≤ z} = ∅ := by
      simp [diskValue_cut, hz]
    rw [eq, zero_error, abs_zero]
    have : 0 ≤ R := by linarith
    positivity

end Paper20
