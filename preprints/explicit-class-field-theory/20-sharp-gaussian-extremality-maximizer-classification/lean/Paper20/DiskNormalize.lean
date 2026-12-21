import Paper20.DiskSample
import Paper20.DiskEdge
import Paper20.DiskFold

/-!
Pass from lattice counts to probabilities. The strict exceedance at 1/4
gives both its own asymptotic and the lower bound for the uniform error.
-/

namespace Paper20
open Paper7 Filter

private noncomputable def lowerSet (R z : ℝ) : Set GInt :=
  {c ∈ diskSample R | diskMax c / Real.sqrt (gnorm c : ℝ) ≤ z}

private lemma exceed_iff (c : GInt) (hc : IsPrimary c) (hn : 5 < gnorm c) :
    ¬ diskMax c / Real.sqrt (gnorm c:ℝ) ≤ 1/4 ↔
      ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
        16 * |KPlusMat M|^2 > gnorm c := by
  have hn' : 0 < (gnorm c : ℝ) := by exact_mod_cast (show 0 < gnorm c by omega)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hn'), disk_le_iff c hc hn]
  push Not
  have bound (M : SL2Zi) :
      1/4 * Real.sqrt (gnorm c:ℝ) < |(KPlusMat M : ℝ)| ↔
      16 * |KPlusMat M|^2 > gnorm c := by
    rw [show (1:ℝ)/4 * Real.sqrt (gnorm c:ℝ) = Real.sqrt (gnorm c:ℝ)/4 by ring,
      div_lt_iff₀ (by norm_num : (0:ℝ) < 4), Real.sqrt_lt hn'.le (by positivity)]
    rw [mul_pow,mul_comm]
    norm_num
    norm_cast
  simp only [bound]

private lemma tail_count (R : ℝ) (hR : 1000 ≤ R) :
    |(((diskSample R) \ lowerSet R (1/4)).ncard : ℝ) - R * Real.sqrt R / 3| ≤
      200 * Real.sqrt R := by
  have he : diskSample R \ lowerSet R (1/4) =
      {c : GInt | IsPrimary c ∧ 5 < gnorm c ∧ (gnorm c:ℝ) ≤ R^2 ∧
        ∃ M : SL2Zi, IsPrimary M.a ∧ M.c = c ∧ ¬ InS5 M.a c ∧
          16 * |KPlusMat M|^2 > gnorm c} := by
    ext c
    constructor
    · rintro ⟨hs,ho⟩
      obtain ⟨hc,hn,hN⟩ := hs
      exact ⟨hc,hn,hN,(exceed_iff _ hc hn).mp (fun h => ho ⟨⟨hc,hn,hN⟩,h⟩)⟩
    · rintro ⟨hc,hn,hN,hM⟩
      exact ⟨⟨hc,hn,hN⟩,fun h => (exceed_iff _ hc hn).mpr hM h.2⟩
  rw [he]
  exact disk_edge_count R hR

private lemma empirical_tail (R z : ℝ) (hD : 0 < ((diskSample R).ncard:ℝ)) :
    1 - diskEmpirical R z =
      ((diskSample R \ lowerSet R z).ncard:ℝ) / (diskSample R).ncard := by
  have hs : (diskSample R).Finite := (disk_finite R).subset fun _ h => h.2.2
  have hl : lowerSet R z ⊆ diskSample R := fun _ h => h.1
  have h := Set.ncard_sdiff_add_ncard (diskSample R) (lowerSet R z) hs (hs.subset hl)
  rw [Set.union_eq_self_of_subset_right hl] at h
  change 1 - ((lowerSet R z).ncard:ℝ) / (diskSample R).ncard = _
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, h, div_self hD.ne']

private lemma den_bounds {R D L : ℝ} (hR : 1 ≤ R) (hL : 0 < L)
    (hbig : 16*L ≤ R) (h : |D - Real.pi * R^2 / 8| ≤ L*(R+1)) :
    0 < D ∧ R^2 ≤ 8*D ∧ |D - Real.pi * R^2 / 8| ≤ 2*L*R := by
  have he : |D - Real.pi * R^2 / 8| ≤ 2*L*R := by nlinarith
  have hb : R^2 ≤ 8*D := by
    nlinarith [(abs_le.mp he).1, mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg R)]
  exact ⟨by nlinarith,hb,he⟩

private lemma ratio_bound {B A D f a b d : ℝ} (hD : 0 < D)
    (hB : |B - A*f| ≤ a) (hA : |D - A| ≤ b) (hf : |f| ≤ d) :
    |B/D - f| ≤ (a + b*d) / D := by
  rw [show B/D - f = ((B - A*f) - (D - A)*f)/D by field_simp; ring,
    abs_div,abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  refine (abs_sub _ _).trans (add_le_add hB ?_)
  rw [abs_mul]
  exact mul_le_mul hA hf (abs_nonneg _) ((abs_nonneg _).trans hA)

/-- The probability of strict exceedance at 1/4 has leading coefficient
8/(3π) and error bounded by a constant times 1/(R√R). -/
theorem disk_endpoint_rate
    (hd : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      |((diskSample R).ncard:ℝ) - Real.pi*R^2/8| ≤ K*(R+1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      |1 - diskEmpirical R (1/4) - 8/(3*Real.pi*Real.sqrt R)| ≤ K/(R*Real.sqrt R) := by
  obtain ⟨L,hL,hcount⟩ := hd
  refine ⟨8*(200+4*L),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (16*L)] with R hR hbig
  have hr : 1 ≤ R := by linarith
  obtain ⟨hpos,hden,herr⟩ := den_bounds hr hL hbig (hcount R hr)
  let t := Real.sqrt R
  let D := ((diskSample R).ncard:ℝ)
  let f := 8 / (3*Real.pi*t)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t^2 = R := Real.sq_sqrt (by linarith)
  have hf : |f| ≤ 2/t := by
    unfold f
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) ht]
    nlinarith [Real.two_le_pi]
  have hid : Real.pi * R^2 / 8 * f = R * Real.sqrt R / 3 := by
    change Real.pi * R^2 / 8 * (8 / (3*Real.pi*t)) = R*t/3
    field_simp
    nlinarith
  have hb := tail_count R hR
  rw [← hid] at hb
  rw [empirical_tail _ _ hpos]
  refine (ratio_bound hpos hb herr hf).trans ?_
  change (200*t + 2*L*R*(2/t)) / D ≤ 8*(200+4*L)/(R*t)
  have hRp : 0 < R := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  have he : (200*t + 2*L*R*(2/t)) * (R*t) = (200+4*L)*R^2 := by
    field_simp
    rw [← ht2]
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ 200+4*L by positivity)]

/-- The uniform discrepancy has order 1/√R. The upper estimate uses
the uniform counting bound. For the lower estimate it suffices to test
the endpoint, where the limiting distribution function equals one. -/
theorem disk_uniform_rate (F : ℝ → ℝ) (hf : F (1/4) = 1) (hb : ∀ z, 0 ≤ F z ∧ F z ≤ 1)
    (hd : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      |((diskSample R).ncard:ℝ) - Real.pi*R^2/8| ≤ K*(R+1))
    (hu : ∃ K : ℝ, 0 < K ∧ ∀ R z : ℝ, 1 ≤ R →
      |({c ∈ diskSample R | diskMax c / Real.sqrt (gnorm c:ℝ) ≤ z}.ncard:ℝ)
        - Real.pi*R^2/8*F z| ≤ K*(R*Real.sqrt R)) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      k / Real.sqrt R ≤ (⨆ z : ℝ, |diskEmpirical R z - F z|) ∧
      (⨆ z : ℝ, |diskEmpirical R z - F z|) ≤ K / Real.sqrt R := by
  obtain ⟨C,hC,htail⟩ := disk_endpoint_rate hd
  obtain ⟨L,hL,hcount⟩ := hd
  obtain ⟨K,hK,hu⟩ := hu
  refine ⟨1/3,8*(K+2*L),by norm_num,by positivity,?_⟩
  filter_upwards [htail,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*L),
    eventually_ge_atTop (3*C)] with R he hr hbig hlarge
  obtain ⟨hpos,hden,herr⟩ := den_bounds hr hL hbig (hcount R hr)
  let t := Real.sqrt R
  let D := ((diskSample R).ncard:ℝ)
  have hR : 0 < R := by linarith
  have ht : 0 < t := Real.sqrt_pos.mpr hR
  have ht2 : t^2 = R := Real.sq_sqrt hR.le
  have hupper (z : ℝ) : |diskEmpirical R z - F z| ≤ 8*(K+2*L)/t := by
    have hz : |F z| ≤ 1 := by rw [abs_of_nonneg (hb z).1]; exact (hb z).2
    refine (ratio_bound hpos (hu R z hr) herr hz).trans ?_
    change (K*(R*t) + 2*L*R*1) / D ≤ 8*(K+2*L)/t
    rw [div_le_div_iff₀ hpos ht]
    calc
      _ ≤ (K*(R*t) + 2*L*R*t) * t := by
        have h1 : 1 ≤ t := by nlinarith
        exact mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left h1 (by positivity)) _) ht.le
      _ = (K+2*L)*R^2 := by linear_combination (K+2*L)*R*ht2
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ K+2*L by positivity)]
  have hbd : BddAbove (Set.range fun z => |diskEmpirical R z - F z|) :=
    ⟨8*(K+2*L)/t, by rintro _ ⟨z,rfl⟩; exact hupper z⟩
  refine ⟨le_trans ?_ (le_ciSup hbd (1/4)), ciSup_le hupper⟩
  have hlead : (2/3:ℝ)/t ≤ 8/(3*Real.pi*t) := by
    rw [div_le_div_iff₀ ht (by positivity)]
    nlinarith [Real.pi_le_four]
  have hrem : C/(R*t) ≤ 1/3/t := by
    rw [div_le_div_iff₀ (by positivity) ht]
    nlinarith
  rw [hf,abs_sub_comm]
  apply le_trans _ (le_abs_self _)
  rw [show (2/3:ℝ)/t = 2*(1/3/t) by ring] at hlead
  linarith only [hlead,hrem,(abs_le.mp he).1]

end Paper20
